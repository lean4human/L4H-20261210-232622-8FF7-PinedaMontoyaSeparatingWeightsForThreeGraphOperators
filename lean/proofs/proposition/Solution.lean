-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.SpectralGraph.PinedaSeparatingWeightsRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ D5.S3.Combinatorics.SpectralGraph.PinedaSeparatingWeightsRefutation.claim
  exact D5.S3.Combinatorics.SpectralGraph.PinedaSeparatingWeightsRefutation.result
