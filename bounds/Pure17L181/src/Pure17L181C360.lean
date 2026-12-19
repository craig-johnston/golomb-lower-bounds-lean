import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78623 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41caa678c41862083102),(4,p 0x10c30a0c58d62863125cb41caa278c41862083102),(12,p 0x10c309cc58d62863125ca41c9a278c41852082902),(8,p 0x8616cc62c631454941c89e58841842082102),(4,p 0x42db2631644841c79a2108),(2,p 0x42d98c6084206962108)] ?_
  decide +kernel

theorem step78624 : Forces 17 181 15 [1,3,8,14,0,0,6,0,9,13,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step98238 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step98239 : Forces 17 181 16 [1,3,8,15,14,0,6,0,9,13,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step98240 : Forces 17 181 16 [1,3,8,0,14,15,6,0,9,13,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x430c28316398a1ac4992d0716830941478e41872083902),(465,p 0x10c2d98c58c628a92838841858841842082102),(233,p 0x42d98c6084202108),(465,p 0xeb66318)] ?_
  decide +kernel

theorem step98241 : Forces 17 181 16 [1,3,8,0,14,0,6,15,9,13,10,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac58c62863124c831468a41852082902),(1,p 0x1d6cc630318c),(1,p 0xeb66318)] ?_
  decide +kernel

theorem step123636 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,10,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123637 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,13,10,15,0,0,5,2] [] Required := by
  refine collision 2 5 9 12 38 ?_
  decide +kernel

theorem step123638 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,13,10,15,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step123639 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,13,10,15,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step152230 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,13,10,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152231 : Forces 17 181 18 [1,3,8,17,14,0,6,0,9,13,10,15,16,0,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step152232 : Forces 17 181 18 [1,3,8,0,14,17,6,0,9,13,10,15,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 31 ?_
  decide +kernel

theorem step152233 : Forces 17 181 18 [1,3,8,0,14,0,6,17,9,13,10,15,16,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step152234 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,13,10,15,16,17,5,2] [] Required := by
  refine collision 8 10 13 15 22 ?_
  decide +kernel

theorem step123640 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,10,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step152230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152231⟩, True.intro⟩, step152232⟩, True.intro⟩, step152233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123641 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,10,15,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98242 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step123636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123637⟩, True.intro⟩, step123638⟩, True.intro⟩, step123639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123640⟩, step123641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123642 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step123643 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,13,10,0,15,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x2141cd428316398a1ac49931072a498a1cc40e61873083982),(25,p 0x2141cd428316398a1ac4992d072a498a1cc40e61873083982),(56,p 0x2141cd428316398a1ac4972d072a498a1cc40e61873083982),(26,p 0x2141cd428316398a18c4972d072a498a1cc40e61873083982),(213,p 0x10a0e6a1358b18c515290726418a),(227,p 0x10a0e69d358b18c515250722398a),(88,p 0x10a0e69b358b18c515250722398a),(126,p 0x10a0e69b318b18c515250722398a),(163,p 0x41ce32631644841c398c),(101,p 0x10738631844841c398c)] ?_
  decide +kernel

theorem step123644 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,13,10,0,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step123645 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,13,10,0,15,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step152235 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,13,10,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152236 : Forces 17 181 18 [1,3,8,17,14,0,6,0,9,13,10,16,15,0,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step152237 : Forces 17 181 18 [1,3,8,0,14,17,6,0,9,13,10,16,15,0,5,2] [] Required := by
  refine collision 4 6 11 13 31 ?_
  decide +kernel

theorem step152238 : Forces 17 181 18 [1,3,8,0,14,0,6,17,9,13,10,16,15,0,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step152239 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,13,10,16,15,17,5,2] [] Required := by
  refine collision 8 10 13 15 22 ?_
  decide +kernel

theorem step123646 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,10,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152236⟩, True.intro⟩, step152237⟩, True.intro⟩, step152238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123647 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,13,10,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98243 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step123642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123643⟩, True.intro⟩, step123644⟩, True.intro⟩, step123645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123646⟩, True.intro⟩, step123647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98244 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,13,10,0,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step78625 : Forces 17 181 15 [1,3,8,0,14,0,6,0,9,13,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98239⟩, True.intro⟩, step98240⟩, True.intro⟩, step98241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98242⟩, step98243⟩, step98244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78626 : Forces 17 181 15 [1,3,8,0,0,14,6,0,9,13,10,0,0,0,5,2] [] Required := by
  refine priced 10006 [(143,p 0x86185062c7314358932620e2d062678e41872083902),(286,p 0x86185062c73143589325a0e29062678e41872083902),(285,p 0x430b66b16318a2a4a0e21061e58841842082102),(286,p 0x430b66316318a2a4a0e21061e58841842082102),(286,p 0x10b663182108162108),(143,p 0x1d6cc630294a)] ?_
  decide +kernel

theorem step78627 : Forces 17 181 15 [1,3,8,0,0,0,6,14,9,13,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step98245 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,13,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464b41caa678c41862083102),(4,p 0x430a0d6106ac6b545cb41caa278c41862083102),(12,p 0x430a0d60e6ac6b545ca41c9a278c41852082902),(8,p 0x10c26b5854941c89e58841842082102),(4,p 0x426b5a44841c79a2108),(2,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step98246 : Forces 17 181 16 [1,3,8,15,0,0,6,0,9,13,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step123648 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,13,10,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123649 : Forces 17 181 17 [1,3,8,16,15,0,6,0,9,13,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step123650 : Forces 17 181 17 [1,3,8,0,15,16,6,0,9,13,10,14,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step123651 : Forces 17 181 17 [1,3,8,0,15,0,6,16,9,13,10,14,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step123652 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,13,10,14,16,0,5,2] [] Required := by
  refine priced 10000 [(290,p 0x10a0e690730839639ca32620e54931478e41872083902),(435,p 0x42839a41cc2e520e4c731468a41852082902),(289,p 0x2141cd2a4a0e44731458841842082102),(580,p 0xe738318c)] ?_
  decide +kernel

theorem step123653 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,13,10,14,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98247 : Forces 17 181 16 [1,3,8,0,15,0,6,0,9,13,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step123648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123649⟩, True.intro⟩, step123650⟩, True.intro⟩, step123651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123652⟩, step123653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98248 : Forces 17 181 16 [1,3,8,0,0,15,6,0,9,13,10,14,0,0,5,2] [] Required := by
  refine priced 10006 [(227,p 0x430a0d6106ac735435a932620e2d062678e41872083902),(228,p 0x430a0d6106ac735435a9325a0e29062678e41872083902),(454,p 0x10c26b5835ab2a4a0e21061e58841842082102),(455,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step98249 : Forces 17 181 16 [1,3,8,0,0,0,6,15,9,13,10,14,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step98250 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,13,10,14,15,0,5,2] [] Required := by
  refine priced 10004 [(288,p 0x2141cd20e61072c7b9464b41caa678e41872083902),(97,p 0x10a0e690730839664b41caa678c41862083102),(192,p 0x10a0e69073073965ca41c99e68a41852082902),(481,p 0x42839a54941c89e58841842082102)] ?_
  decide +kernel

theorem step98251 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,13,10,14,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step78628 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step98245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98246⟩, step98247⟩, step98248⟩, True.intro⟩, step98249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98250⟩, step98251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78629 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,10,0,14,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42839a6cd62c631454941c89e58a41842082102),(1666,p 0x318c1a294a)] ?_
  decide +kernel

theorem step78630 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,13,10,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step61862 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,13,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78624⟩, step78625⟩, step78626⟩, True.intro⟩, step78627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78628⟩, step78629⟩, step78630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78631 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,10,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step78632 : Forces 17 181 15 [1,3,8,14,0,0,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b31492e520e4d11ca40c51852882942),(769,p 0x216cd6b0b94a49321071e314a)] ?_
  decide +kernel

theorem step98252 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,10,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step98253 : Forces 17 181 16 [1,3,8,15,14,0,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step98254 : Forces 17 181 16 [1,3,8,0,14,15,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step123654 : Forces 17 181 17 [1,3,8,0,14,0,6,15,9,0,10,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step123655 : Forces 17 181 17 [1,3,8,16,14,0,6,15,9,0,10,13,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step123656 : Forces 17 181 17 [1,3,8,0,14,16,6,15,9,0,10,13,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 30 ?_
  decide +kernel

theorem step123657 : Forces 17 181 17 [1,3,8,0,14,0,6,15,9,16,10,13,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x86141ac20d58d6a86b5254931478e41872083902),(697,p 0x218506b06b564c831468a41852082902),(465,p 0x74d6b4318c)] ?_
  decide +kernel

theorem step123658 : Forces 17 181 17 [1,3,8,0,14,0,6,15,9,0,10,13,16,0,5,2] [] Required := by
  refine priced 10002 [(364,p 0x2141cd20e61072cd9aa48c5205a8e54931478e41862083102),(545,p 0x2141cd20e60e72cc98a48b520528e4c831468a41852082902),(182,p 0xe738318c)] ?_
  decide +kernel

theorem step123659 : Forces 17 181 17 [1,3,8,0,14,0,6,15,9,0,10,13,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98255 : Forces 17 181 16 [1,3,8,0,14,0,6,15,9,0,10,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123655⟩, True.intro⟩, step123656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123657⟩, True.intro⟩, True.intro⟩, step123658⟩, step123659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123660 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,10,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123661 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,15,10,13,0,0,5,2] [] Required := by
  refine collision 2 5 9 12 38 ?_
  decide +kernel

theorem step123662 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,15,10,13,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835635aa1ad4992d0714830941478e41872083902),(2,p 0x74d6b44210)] ?_
  decide +kernel

theorem step123663 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,15,10,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step152240 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,15,10,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152241 : Forces 17 181 18 [1,3,8,17,14,0,6,0,9,15,10,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step152242 : Forces 17 181 18 [1,3,8,0,14,17,6,0,9,15,10,13,16,0,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step152243 : Forces 17 181 18 [1,3,8,0,14,0,6,17,9,15,10,13,16,0,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step152244 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,15,10,13,16,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step123664 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,10,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step152240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152241⟩, True.intro⟩, step152242⟩, True.intro⟩, step152243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123665 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,10,13,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98256 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,15,10,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step123660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123661⟩, True.intro⟩, step123662⟩, True.intro⟩, step123663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123664⟩, step123665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123666 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,10,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59b3149325a0e54931478c41862083102),(4,p 0x42839a41cc20e59b31492e5a0e54831478c41862083102),(12,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(8,p 0x10a0e6992d492a4a0e44731458841842082102),(4,p 0x20e717294922420e3c63142108),(2,p 0x839c294a1084063182108)] ?_
  decide +kernel

theorem step123667 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,0,10,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step123668 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,0,10,13,15,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x2141cd20e61072cd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step123669 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,0,10,13,15,0,5,2] [] Required := by
  refine priced 10002 [(364,p 0x2141cd20e61072cd9aa48c5205a8e54931478e41862083102),(545,p 0x2141cd20e60e72cc98a48b520528e4c831468a41852082902),(182,p 0xe738318c)] ?_
  decide +kernel

theorem step123670 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,16,10,13,15,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10a0e690730839639ca325a0e54931478e41872083902),(2,p 0x850734839839cb2e520e4c831468a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step123671 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,10,13,15,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98257 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,10,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step123666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123667⟩, True.intro⟩, step123668⟩, True.intro⟩, step123669⟩, True.intro⟩, step123670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123672 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,10,13,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step123673 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,0,10,13,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step123674 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,0,10,13,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step123675 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,0,10,13,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152245 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,16,10,13,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152246 : Forces 17 181 18 [1,3,8,17,14,0,6,0,9,16,10,13,0,15,5,2] [] Required := by
  refine collision 2 5 9 12 39 ?_
  decide +kernel

theorem step152247 : Forces 17 181 18 [1,3,8,0,14,17,6,0,9,16,10,13,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step152248 : Forces 17 181 18 [1,3,8,0,14,0,6,17,9,16,10,13,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step152249 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,16,10,13,17,15,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step123676 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,16,10,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step152245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152246⟩, True.intro⟩, step152247⟩, True.intro⟩, step152248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152250 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,0,10,13,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step152251 : Forces 17 181 18 [1,3,8,17,14,0,6,0,9,0,10,13,16,15,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step152252 : Forces 17 181 18 [1,3,8,0,14,17,6,0,9,0,10,13,16,15,5,2] [] Required := by
  refine collision 4 6 12 14 31 ?_
  decide +kernel

theorem step152253 : Forces 17 181 18 [1,3,8,0,14,0,6,17,9,0,10,13,16,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step152254 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,17,10,13,16,15,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step123677 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,10,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step152250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152251⟩, True.intro⟩, step152252⟩, True.intro⟩, step152253⟩, True.intro⟩, step152254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98258 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,10,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step123672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123673⟩, True.intro⟩, step123674⟩, True.intro⟩, step123675⟩, True.intro⟩, step123676⟩, True.intro⟩, True.intro⟩, step123677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78633 : Forces 17 181 15 [1,3,8,0,14,0,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98253⟩, True.intro⟩, step98254⟩, True.intro⟩, step98255⟩, True.intro⟩, step98256⟩, True.intro⟩, True.intro⟩, step98257⟩, step98258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98259 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,0,10,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e29062678c41862083102),(4,p 0x86141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x86141ac1cd59b31492e520e25062278c41852082902),(8,p 0x4309ad6192d492a4a0e21061e58841842082102),(4,p 0x84d6b4b94a49121071a2108),(2,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step98260 : Forces 17 181 16 [1,3,8,15,0,14,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step98261 : Forces 17 181 16 [1,3,8,0,15,14,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step98262 : Forces 17 181 16 [1,3,8,0,0,14,6,15,9,0,10,13,0,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0d6106acd9aa48c520628e2d462678e41872083902),(223,p 0x10c26b5835ab325a9229481e58841842082102),(222,p 0x86135ac1ad5972d491e58841842082102),(667,p 0x426b5a294a162108)] ?_
  decide +kernel

theorem step98263 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,15,10,13,0,0,5,2] [] Required := by
  refine priced 10006 [(227,p 0x430a0d6106ac735435a932620e2d062678e41872083902),(228,p 0x430a0d6106ac735435a9325a0e29062678e41872083902),(454,p 0x10c26b5835ab2a4a0e21061e58841842082102),(455,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step98264 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,0,10,13,15,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x42839a41cc20e59b3549325a0e29062678e41862083102),(527,p 0x2141cd1ce6192d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step98265 : Forces 17 181 16 [1,3,8,0,0,14,6,0,9,0,10,13,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78634 : Forces 17 181 15 [1,3,8,0,0,14,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98260⟩, step98261⟩, True.intro⟩, True.intro⟩, step98262⟩, True.intro⟩, step98263⟩, True.intro⟩, True.intro⟩, step98264⟩, step98265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78635 : Forces 17 181 15 [1,3,8,0,0,0,6,14,9,0,10,13,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step78636 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,14,10,13,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step78637 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,10,13,14,0,5,2] [] Required := by
  refine priced 68 [(1,p 0x850734839841cb366a9264b41caa678e41872083902),(1,p 0x850734839841cb366a9264b41caa678e41862083102),(2,p 0x850734839839cb3662925ca41c9a268a41852082902),(4,p 0x2141cd325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step98266 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,0,10,13,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41caa678c41862083102),(4,p 0x42835841ab3662925cb41caa278c41862083102),(12,p 0x42835839ab3662925ca41c9a278c41852082902),(8,p 0x2135ac325a9254941c89e58841842082102),(4,p 0x35ad2e529244841c79a2108),(2,p 0x35ad14a5084206962108)] ?_
  decide +kernel

theorem step98267 : Forces 17 181 16 [1,3,8,15,0,0,6,0,9,0,10,13,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step123678 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,0,10,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step123679 : Forces 17 181 17 [1,3,8,16,15,0,6,0,9,0,10,13,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step123680 : Forces 17 181 17 [1,3,8,0,15,16,6,0,9,0,10,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step123681 : Forces 17 181 17 [1,3,8,0,15,0,6,16,9,0,10,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step152255 : Forces 17 181 18 [1,3,8,0,15,0,6,0,9,16,10,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152256 : Forces 17 181 18 [1,3,8,17,15,0,6,0,9,16,10,13,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step152257 : Forces 17 181 18 [1,3,8,0,15,17,6,0,9,16,10,13,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step152258 : Forces 17 181 18 [1,3,8,0,15,0,6,17,9,16,10,13,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step152259 : Forces 17 181 18 [1,3,8,0,15,0,6,0,9,16,10,13,17,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step123682 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,16,10,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step152255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152256⟩, True.intro⟩, step152257⟩, True.intro⟩, step152258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123683 : Forces 17 181 17 [1,3,8,0,15,0,6,0,9,0,10,13,16,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x192d492a4a0e44731458a41842082102),(1,p 0x192d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step98268 : Forces 17 181 16 [1,3,8,0,15,0,6,0,9,0,10,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step123678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123679⟩, True.intro⟩, step123680⟩, True.intro⟩, step123681⟩, True.intro⟩, step123682⟩, True.intro⟩, True.intro⟩, step123683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98269 : Forces 17 181 16 [1,3,8,0,0,15,6,0,9,0,10,13,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step98270 : Forces 17 181 16 [1,3,8,0,0,0,6,15,9,0,10,13,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step98271 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,15,10,13,0,14,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b06b564c941c79e58841842082102),(1,p 0x1ad69321071e5922106),(1,p 0x1ad6884207962108)] ?_
  decide +kernel

theorem step98272 : Forces 17 181 16 [1,3,8,0,0,0,6,0,9,0,10,13,15,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x3662925ca41c9a278c41852082902),(1,p 0x325a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step78638 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,10,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step98266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98267⟩, step98268⟩, step98269⟩, True.intro⟩, step98270⟩, True.intro⟩, step98271⟩, True.intro⟩, True.intro⟩, step98272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61863 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,10,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step78631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78632⟩, step78633⟩, step78634⟩, True.intro⟩, step78635⟩, True.intro⟩, step78636⟩, True.intro⟩, True.intro⟩, step78637⟩, step78638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78639 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,10,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b36629264b41caa678c41862083102),(4,p 0x10a0e6a1418b3662925cb41caa278c41862083102),(12,p 0x10a0e6a1398b3662925ca41c9a278c41852082902),(8,p 0x10a0e69b318b325a9254941c89e58841842082102),(4,p 0x20e719318b2e529244841c79a2108),(2,p 0x839c318c14a5084206962108)] ?_
  decide +kernel

theorem step78640 : Forces 17 181 15 [1,3,8,14,0,0,6,0,9,0,10,0,13,0,5,2] [] Required := by
  refine priced 4999 [(206,p 0x8507350a0c59b35492e5a0e5511ca40e51872883942),(155,p 0x850734e9ac59931492a4a0e44f14a40a51852882942),(103,p 0x10a0e69b318b325a9254941c89e2948),(206,p 0x42739a6cc62cb94a49321071e294a)] ?_
  decide +kernel

theorem step98273 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,10,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step98274 : Forces 17 181 16 [1,3,8,15,14,0,6,0,9,0,10,0,13,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x42839a85062ce9aa49931072a498a1cc40e61873083982),(25,p 0x42839a85062ce9aa4992d072a498a1cc40e61873083982),(56,p 0x42839a85062ce9aa4972d072a498a1cc40e61873083982),(26,p 0x42839a85062ce98a4972d072a498a1cc40e61873083982),(213,p 0x42839a84d62cc96a495290726418a),(227,p 0x42839a74d62cc96a495250722398a),(88,p 0x42839a6cd62cc96a495250722398a),(126,p 0x42839a6cc62cc96a495250722398a),(163,p 0x20e719318b2e529244841c398c),(51,p 0x20e70c6305a9444841c398c),(50,p 0x20e70c630529444841c398c)] ?_
  decide +kernel

theorem step98275 : Forces 17 181 16 [1,3,8,0,14,15,6,0,9,0,10,0,13,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42839a85062cd9aa4972d0714830941478e41872083902),(476,p 0x2141cd366b165cb524992838841858841842082102),(1429,p 0x39ce18c60a5284210)] ?_
  decide +kernel

theorem step98276 : Forces 17 181 16 [1,3,8,0,14,0,6,15,9,0,10,0,13,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x42839a85062cd9aa48c5205a8e54931478e41862083102),(334,p 0x2141cd366b1664b524529044731458a41842082102),(333,p 0x2141cd366b1664b524529044731458841842082102),(333,p 0x10a0e69b358b2e5a9244731458841842082102)] ?_
  decide +kernel

theorem step123684 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,10,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step123685 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,15,10,0,13,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step123686 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,15,10,0,13,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x2141cd428316398a1ac4992d0714830941478e41872083902),(645,p 0x850734d9ac58c628a92838841858841842082102),(322,p 0x850734d9ac58c628992838841858841842082102)] ?_
  decide +kernel

theorem step123687 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,15,10,0,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step152260 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,15,10,16,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152261 : Forces 17 181 18 [1,3,8,17,14,0,6,0,9,15,10,16,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step170999 : Forces 17 181 19 [1,3,8,0,14,17,6,0,9,15,10,16,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step171000 : Forces 17 181 19 [1,3,8,18,14,17,6,0,9,15,10,16,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step171001 : Forces 17 181 19 [1,3,8,0,14,17,6,18,9,15,10,16,13,0,5,2] [] Required := by
  refine collision 5 8 9 12 41 ?_
  decide +kernel

theorem step171002 : Forces 17 181 19 [1,3,8,0,14,17,6,0,9,15,10,16,13,18,5,2] [] Required := by
  refine collision 9 11 13 16 25 ?_
  decide +kernel

theorem step152262 : Forces 17 181 18 [1,3,8,0,14,17,6,0,9,15,10,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step170999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152263 : Forces 17 181 18 [1,3,8,0,14,0,6,17,9,15,10,16,13,0,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step152264 : Forces 17 181 18 [1,3,8,0,14,0,6,0,9,15,10,16,13,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step123688 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,10,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step152260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152261⟩, True.intro⟩, step152262⟩, True.intro⟩, step152263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123689 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,15,10,0,13,16,5,2] [] Required := by
  refine collision 8 11 12 15 34 ?_
  decide +kernel

theorem step98277 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,15,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step123684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123685⟩, True.intro⟩, step123686⟩, True.intro⟩, step123687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123688⟩, True.intro⟩, step123689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123690 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,10,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59b3149325a0e54931478c41862083102),(4,p 0x42839a41cc20e59b31492e5a0e54831478c41862083102),(12,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(8,p 0x10a0e6992d492a4a0e44731458841842082102),(4,p 0x20e717294922420e3c63142108),(2,p 0x839c294a1084063182108)] ?_
  decide +kernel

theorem step123691 : Forces 17 181 17 [1,3,8,16,14,0,6,0,9,0,10,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step123692 : Forces 17 181 17 [1,3,8,0,14,16,6,0,9,0,10,15,13,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141cd20e61072cd9aa4992d0714830941478e41862083102),(833,p 0x42839a64b524992838841858841842082102)] ?_
  decide +kernel

theorem step123693 : Forces 17 181 17 [1,3,8,0,14,0,6,16,9,0,10,15,13,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step123694 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,16,10,15,13,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step123695 : Forces 17 181 17 [1,3,8,0,14,0,6,0,9,0,10,15,13,16,5,2] [] Required := by
  refine priced 11 [(1,p 0x192d492a4a0e44731458a41842082102),(1,p 0x192d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step98278 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,10,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step123690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123691⟩, True.intro⟩, step123692⟩, True.intro⟩, step123693⟩, True.intro⟩, step123694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98279 : Forces 17 181 16 [1,3,8,0,14,0,6,0,9,0,10,0,13,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac5992d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step78641 : Forces 17 181 15 [1,3,8,0,14,0,6,0,9,0,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step98273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98274⟩, True.intro⟩, step98275⟩, True.intro⟩, step98276⟩, True.intro⟩, step98277⟩, True.intro⟩, step98278⟩, True.intro⟩, step98279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78642 : Forces 17 181 15 [1,3,8,0,0,14,6,0,9,0,10,0,13,0,5,2] [] Required := by
  refine priced 10005 [(140,p 0x8507350a0c59b3549325a0e29062678e41872083902),(140,p 0x8507350a0c59b3549325a0e29062678e41862083102),(140,p 0x8507350a0c59b35492e5a0e29062678e41862083102),(419,p 0x850734d9ac5992d492a4a0e21061e58841842082102),(350,p 0x850734d9ac5972d49264a0e21061e58841842082102),(349,p 0x39ce18c60a528294a)] ?_
  decide +kernel

theorem step78643 : Forces 17 181 15 [1,3,8,0,0,0,6,14,9,0,10,0,13,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x8507350a0c59b354918a40c51cba688e41872083902),(223,p 0x85073509cc59b314916a40b51c9a278a41852082902),(56,p 0x850734e9ac5992d4914a40a51c99e58a41852082902),(894,p 0x42839a6cd62cb96a48a52089e58841842082102),(782,p 0xc630294a)] ?_
  decide +kernel

theorem step78644 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,14,10,0,13,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42839a6cd62c631454941c89e58a41842082102),(1666,p 0x318c1a294a)] ?_
  decide +kernel

theorem step78645 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,10,14,13,0,5,2] [] Required := by
  refine priced 68 [(1,p 0x850734839841cb366a9264b41caa678e41872083902),(1,p 0x850734839841cb366a9264b41caa678e41862083102),(2,p 0x850734839839cb3662925ca41c9a268a41852082902),(4,p 0x2141cd325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step78646 : Forces 17 181 15 [1,3,8,0,0,0,6,0,9,0,10,0,13,14,5,2] [] Required := by
  refine priced 73 [(1,p 0x1d358b325a9254941c89e58a41852082902),(3,p 0x1d358b325a9254941c89e58841842082102),(5,p 0x1d358b325a924c941c89e58841842082102),(4,p 0x1b318b325a924c941c89e58841842082102),(1,p 0x1b318b2e5a924c941c79e58841842082102)] ?_
  decide +kernel

theorem step61864 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step78639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78640⟩, step78641⟩, step78642⟩, True.intro⟩, step78643⟩, True.intro⟩, step78644⟩, True.intro⟩, step78645⟩, True.intro⟩, step78646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61865 : Forces 17 181 14 [1,3,8,0,0,0,6,0,9,0,10,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

end Pure17L181
