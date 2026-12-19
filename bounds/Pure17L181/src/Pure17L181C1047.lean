import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89610 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step89611 : Forces 17 181 15 [1,3,14,10,0,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step111992 : Forces 17 181 16 [1,3,0,10,14,0,9,0,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step111993 : Forces 17 181 16 [1,3,15,10,14,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step111994 : Forces 17 181 16 [1,3,0,10,14,15,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step111995 : Forces 17 181 16 [1,3,0,10,14,0,9,15,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step141563 : Forces 17 181 17 [1,3,0,10,14,0,9,0,15,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step141564 : Forces 17 181 17 [1,3,16,10,14,0,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164819 : Forces 17 181 18 [1,3,0,10,14,16,9,0,15,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step164820 : Forces 17 181 18 [1,3,17,10,14,16,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164821 : Forces 17 181 18 [1,3,0,10,14,16,9,17,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step164822 : Forces 17 181 18 [1,3,0,10,14,16,9,0,15,8,12,17,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b565ca41c420c2c518828c2)] ?_
  decide +kernel

theorem step164823 : Forces 17 181 18 [1,3,0,10,14,16,9,0,15,8,12,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step141565 : Forces 17 181 17 [1,3,0,10,14,16,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164822⟩, step164823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141566 : Forces 17 181 17 [1,3,0,10,14,0,9,16,15,8,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c628631244731439882c518828c2)] ?_
  decide +kernel

theorem step141567 : Forces 17 181 17 [1,3,0,10,14,0,9,0,15,8,12,16,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831439882c518828c2),(555,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141568 : Forces 17 181 17 [1,3,0,10,14,0,9,0,15,8,12,0,16,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x84e62c6b1431892e520e4c8314398834518828c2),(527,p 0x426b16318a2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step111996 : Forces 17 181 16 [1,3,0,10,14,0,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141564⟩, True.intro⟩, True.intro⟩, step141565⟩, True.intro⟩, step141566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141567⟩, step141568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111997 : Forces 17 181 16 [1,3,0,10,14,0,9,0,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(278,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(555,p 0x10a0d60d6accae520e44731439882c518828c2),(93,p 0x84e6b0baa4a0e44731431882c518828c2),(555,p 0x4c8420318c)] ?_
  decide +kernel

theorem step111998 : Forces 17 181 16 [1,3,0,10,14,0,9,0,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x10a0c58e628cae5a0e548314418834618830c2),(667,p 0x109ac58c628bae520e44731439882c518828c2),(333,p 0x4c8420318c)] ?_
  decide +kernel

theorem step89612 : Forces 17 181 15 [1,3,0,10,14,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111993⟩, True.intro⟩, True.intro⟩, step111994⟩, True.intro⟩, step111995⟩, step111996⟩, True.intro⟩, True.intro⟩, step111997⟩, step111998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111999 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112000 : Forces 17 181 16 [1,3,15,10,0,14,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420294a)] ?_
  decide +kernel

theorem step141569 : Forces 17 181 17 [1,3,0,10,15,14,9,0,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step141570 : Forces 17 181 17 [1,3,16,10,15,14,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141571 : Forces 17 181 17 [1,3,0,10,15,14,9,16,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step164824 : Forces 17 181 18 [1,3,0,10,15,14,9,0,16,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step164825 : Forces 17 181 18 [1,3,17,10,15,14,9,0,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164826 : Forces 17 181 18 [1,3,0,10,15,14,9,17,16,8,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d62463103c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step164827 : Forces 17 181 18 [1,3,0,10,15,14,9,0,16,8,12,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step164828 : Forces 17 181 18 [1,3,0,10,15,14,9,0,16,8,12,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141572 : Forces 17 181 17 [1,3,0,10,15,14,9,0,16,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164827⟩, step164828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141573 : Forces 17 181 17 [1,3,0,10,15,14,9,0,0,8,12,16,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(185,p 0x109cd61754941c420c2c518828c2),(555,p 0x264210)] ?_
  decide +kernel

theorem step141574 : Forces 17 181 17 [1,3,0,10,15,14,9,0,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112001 : Forces 17 181 16 [1,3,0,10,15,14,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141571⟩, step141572⟩, True.intro⟩, True.intro⟩, step141573⟩, step141574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141575 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step141576 : Forces 17 181 17 [1,3,16,10,0,14,9,15,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164829 : Forces 17 181 18 [1,3,0,10,16,14,9,15,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164830 : Forces 17 181 18 [1,3,17,10,16,14,9,15,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164831 : Forces 17 181 18 [1,3,0,10,16,14,9,15,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step174791 : Forces 17 181 19 [1,3,0,10,16,14,9,15,0,8,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174792 : Forces 17 181 19 [1,3,18,10,16,14,9,15,0,8,12,17,0,6,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x426b585ca4a04a4e),(667,p 0x2135ac2a4a50)] ?_
  decide +kernel

theorem step174793 : Forces 17 181 19 [1,3,0,10,16,14,9,15,18,8,12,17,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step174794 : Forces 17 181 19 [1,3,0,10,16,14,9,15,0,8,12,17,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step164832 : Forces 17 181 18 [1,3,0,10,16,14,9,15,0,8,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164833 : Forces 17 181 18 [1,3,0,10,16,14,9,15,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step141577 : Forces 17 181 17 [1,3,0,10,16,14,9,15,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164831⟩, True.intro⟩, True.intro⟩, step164832⟩, step164833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141578 : Forces 17 181 17 [1,3,0,10,0,14,9,15,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step164834 : Forces 17 181 18 [1,3,0,10,0,14,9,15,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164835 : Forces 17 181 18 [1,3,17,10,0,14,9,15,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174795 : Forces 17 181 19 [1,3,0,10,17,14,9,15,0,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174796 : Forces 17 181 19 [1,3,18,10,17,14,9,15,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 28 ?_
  decide +kernel

theorem step174797 : Forces 17 181 19 [1,3,0,10,17,14,9,15,18,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step174798 : Forces 17 181 19 [1,3,0,10,17,14,9,15,0,8,12,16,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step164836 : Forces 17 181 18 [1,3,0,10,17,14,9,15,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164837 : Forces 17 181 18 [1,3,0,10,0,14,9,15,17,8,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step164838 : Forces 17 181 18 [1,3,0,10,0,14,9,15,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141579 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164835⟩, True.intro⟩, step164836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141580 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 10003 [(385,p 0x85062c831464c4a05a4e292626414834618830c2),(384,p 0x3a6316318a2e525025271e314824418820c2),(769,p 0xc98c59525281a294824318818c2)] ?_
  decide +kernel

theorem step112002 : Forces 17 181 16 [1,3,0,10,0,14,9,15,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141576⟩, True.intro⟩, step141577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141578⟩, True.intro⟩, True.intro⟩, step141579⟩, step141580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112003 : Forces 17 181 16 [1,3,0,10,0,14,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step141581 : Forces 17 181 17 [1,3,0,10,0,14,9,0,0,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step141582 : Forces 17 181 17 [1,3,16,10,0,14,9,0,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164839 : Forces 17 181 18 [1,3,0,10,16,14,9,0,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa32c96838a4184a0a34618830c2),(4,p 0x8506b0835635aa32b96838a418420a34618830c2),(12,p 0x8506b0735635aa32b948389418420a34518828c2),(8,p 0x109ad61754941c420c24418820c2),(4,p 0xd6b4aa2420e1c318818c2),(2,p 0x35ad2642101c318818c2)] ?_
  decide +kernel

theorem step164840 : Forces 17 181 18 [1,3,17,10,16,14,9,0,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step164841 : Forces 17 181 18 [1,3,0,10,16,14,9,17,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step174799 : Forces 17 181 19 [1,3,0,10,16,14,9,0,17,8,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174800 : Forces 17 181 19 [1,3,18,10,16,14,9,0,17,8,12,15,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x39ad22420e)] ?_
  decide +kernel

theorem step174801 : Forces 17 181 19 [1,3,0,10,16,14,9,18,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174802 : Forces 17 181 19 [1,3,0,10,16,14,9,0,17,8,12,15,18,6,5,2] [] Required := by
  refine collision 4 7 11 14 39 ?_
  decide +kernel

theorem step164842 : Forces 17 181 18 [1,3,0,10,16,14,9,0,17,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164843 : Forces 17 181 18 [1,3,0,10,16,14,9,0,0,8,12,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step141583 : Forces 17 181 17 [1,3,0,10,16,14,9,0,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164841⟩, step164842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164844 : Forces 17 181 18 [1,3,0,10,0,14,9,16,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164845 : Forces 17 181 18 [1,3,17,10,0,14,9,16,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step164846 : Forces 17 181 18 [1,3,0,10,17,14,9,16,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step164847 : Forces 17 181 18 [1,3,0,10,0,14,9,16,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step164848 : Forces 17 181 18 [1,3,0,10,0,14,9,16,0,8,12,15,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141584 : Forces 17 181 17 [1,3,0,10,0,14,9,16,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164845⟩, True.intro⟩, step164846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164849 : Forces 17 181 18 [1,3,0,10,0,14,9,0,16,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164850 : Forces 17 181 18 [1,3,17,10,0,14,9,0,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step164851 : Forces 17 181 18 [1,3,0,10,17,14,9,0,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step174803 : Forces 17 181 19 [1,3,0,10,0,14,9,17,16,8,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174804 : Forces 17 181 19 [1,3,18,10,0,14,9,17,16,8,12,15,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac1e3148)] ?_
  decide +kernel

theorem step174805 : Forces 17 181 19 [1,3,0,10,18,14,9,17,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step174806 : Forces 17 181 19 [1,3,0,10,0,14,9,17,16,8,12,15,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step164852 : Forces 17 181 18 [1,3,0,10,0,14,9,17,16,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174804⟩, True.intro⟩, step174805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164853 : Forces 17 181 18 [1,3,0,10,0,14,9,0,16,8,12,15,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141585 : Forces 17 181 17 [1,3,0,10,0,14,9,0,16,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164850⟩, True.intro⟩, step164851⟩, True.intro⟩, True.intro⟩, step164852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141586 : Forces 17 181 17 [1,3,0,10,0,14,9,0,0,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112004 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141582⟩, True.intro⟩, step141583⟩, True.intro⟩, True.intro⟩, step141584⟩, step141585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112005 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 10005 [(313,p 0x10a0c590628cae5a0e290622414834618830c2),(937,p 0xe98c58c628baa4a0e21061e314824418820c2),(104,p 0x3663165d321071e314824418820c2),(208,p 0x94a4294a)] ?_
  decide +kernel

theorem step89613 : Forces 17 181 15 [1,3,0,10,0,14,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112000⟩, True.intro⟩, step112001⟩, True.intro⟩, True.intro⟩, step112002⟩, step112003⟩, True.intro⟩, True.intro⟩, step112004⟩, step112005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112006 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step112007 : Forces 17 181 16 [1,3,15,10,0,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step141587 : Forces 17 181 17 [1,3,0,10,15,0,9,14,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step141588 : Forces 17 181 17 [1,3,16,10,15,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141589 : Forces 17 181 17 [1,3,0,10,15,16,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step141590 : Forces 17 181 17 [1,3,0,10,15,0,9,14,16,8,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step164854 : Forces 17 181 18 [1,3,0,10,15,0,9,14,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step164855 : Forces 17 181 18 [1,3,17,10,15,0,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174807 : Forces 17 181 19 [1,3,0,10,15,17,9,14,0,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174808 : Forces 17 181 19 [1,3,18,10,15,17,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 28 ?_
  decide +kernel

theorem step174809 : Forces 17 181 19 [1,3,0,10,15,17,9,14,18,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step174810 : Forces 17 181 19 [1,3,0,10,15,17,9,14,0,8,12,16,18,6,5,2] [] Required := by
  refine collision 5 8 11 14 40 ?_
  decide +kernel

theorem step164856 : Forces 17 181 18 [1,3,0,10,15,17,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164857 : Forces 17 181 18 [1,3,0,10,15,0,9,14,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step164858 : Forces 17 181 18 [1,3,0,10,15,0,9,14,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141591 : Forces 17 181 17 [1,3,0,10,15,0,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164855⟩, True.intro⟩, True.intro⟩, step164856⟩, True.intro⟩, True.intro⟩, step164857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141592 : Forces 17 181 17 [1,3,0,10,15,0,9,14,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x84e62c63145cb4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step112008 : Forces 17 181 16 [1,3,0,10,15,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141588⟩, True.intro⟩, True.intro⟩, step141589⟩, True.intro⟩, True.intro⟩, step141590⟩, True.intro⟩, True.intro⟩, step141591⟩, step141592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141593 : Forces 17 181 17 [1,3,0,10,0,15,9,14,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step141594 : Forces 17 181 17 [1,3,16,10,0,15,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164859 : Forces 17 181 18 [1,3,0,10,16,15,9,14,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164860 : Forces 17 181 18 [1,3,17,10,16,15,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164861 : Forces 17 181 18 [1,3,0,10,16,15,9,14,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step174811 : Forces 17 181 19 [1,3,0,10,16,15,9,14,0,8,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174812 : Forces 17 181 19 [1,3,18,10,16,15,9,14,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 1 4 4 6 31 ?_
  decide +kernel

theorem step174813 : Forces 17 181 19 [1,3,0,10,16,15,9,14,18,8,12,17,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step174814 : Forces 17 181 19 [1,3,0,10,16,15,9,14,0,8,12,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step164862 : Forces 17 181 18 [1,3,0,10,16,15,9,14,0,8,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164863 : Forces 17 181 18 [1,3,0,10,16,15,9,14,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step141595 : Forces 17 181 17 [1,3,0,10,16,15,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164861⟩, True.intro⟩, True.intro⟩, step164862⟩, step164863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141596 : Forces 17 181 17 [1,3,0,10,0,15,9,14,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step164864 : Forces 17 181 18 [1,3,0,10,0,15,9,14,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164865 : Forces 17 181 18 [1,3,17,10,0,15,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174815 : Forces 17 181 19 [1,3,0,10,17,15,9,14,0,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174816 : Forces 17 181 19 [1,3,18,10,17,15,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 28 ?_
  decide +kernel

theorem step174817 : Forces 17 181 19 [1,3,0,10,17,15,9,14,18,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step174818 : Forces 17 181 19 [1,3,0,10,17,15,9,14,0,8,12,16,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164866 : Forces 17 181 18 [1,3,0,10,17,15,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164867 : Forces 17 181 18 [1,3,0,10,0,15,9,14,17,8,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step164868 : Forces 17 181 18 [1,3,0,10,0,15,9,14,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141597 : Forces 17 181 17 [1,3,0,10,0,15,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164865⟩, True.intro⟩, step164866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141598 : Forces 17 181 17 [1,3,0,10,0,15,9,14,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 10003 [(385,p 0x85062c831464c4a05a4e292626414834618830c2),(384,p 0x3a6316318a2e525025271e314824418820c2),(769,p 0xc98c59525281a294824318818c2)] ?_
  decide +kernel

theorem step112009 : Forces 17 181 16 [1,3,0,10,0,15,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141594⟩, True.intro⟩, step141595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141596⟩, True.intro⟩, True.intro⟩, step141597⟩, step141598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112010 : Forces 17 181 16 [1,3,0,10,0,0,9,14,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step141599 : Forces 17 181 17 [1,3,0,10,0,0,9,14,0,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step141600 : Forces 17 181 17 [1,3,16,10,0,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164869 : Forces 17 181 18 [1,3,0,10,16,0,9,14,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step164870 : Forces 17 181 18 [1,3,17,10,16,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step164871 : Forces 17 181 18 [1,3,0,10,16,17,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164872 : Forces 17 181 18 [1,3,0,10,16,0,9,14,17,8,12,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644731439882c518828c2)] ?_
  decide +kernel

theorem step164873 : Forces 17 181 18 [1,3,0,10,16,0,9,14,0,8,12,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step141601 : Forces 17 181 17 [1,3,0,10,16,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164870⟩, True.intro⟩, True.intro⟩, step164871⟩, True.intro⟩, True.intro⟩, step164872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164874 : Forces 17 181 18 [1,3,0,10,0,16,9,14,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164875 : Forces 17 181 18 [1,3,17,10,0,16,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step164876 : Forces 17 181 18 [1,3,0,10,17,16,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step164877 : Forces 17 181 18 [1,3,0,10,0,16,9,14,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step164878 : Forces 17 181 18 [1,3,0,10,0,16,9,14,0,8,12,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step141602 : Forces 17 181 17 [1,3,0,10,0,16,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164875⟩, True.intro⟩, step164876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141603 : Forces 17 181 17 [1,3,0,10,0,0,9,14,16,8,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(392,p 0x2141ac1cd58d6a89a239482c518828c2),(196,p 0x10a0d60d6ac89e39482c518828c2),(785,p 0x84d6b089e294824418820c2),(1176,p 0x1a294a)] ?_
  decide +kernel

theorem step141604 : Forces 17 181 17 [1,3,0,10,0,0,9,14,0,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112011 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141600⟩, True.intro⟩, step141601⟩, step141602⟩, True.intro⟩, True.intro⟩, step141603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112012 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x109cc58d628b96940a49c8a239482c518828c2),(417,p 0xd98c58c628b94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step89614 : Forces 17 181 15 [1,3,0,10,0,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112007⟩, True.intro⟩, step112008⟩, step112009⟩, True.intro⟩, True.intro⟩, step112010⟩, True.intro⟩, True.intro⟩, step112011⟩, step112012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112013 : Forces 17 181 16 [1,3,0,10,0,0,9,0,14,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step112014 : Forces 17 181 16 [1,3,15,10,0,0,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step112015 : Forces 17 181 16 [1,3,0,10,15,0,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2184e62c631431892e520e4c831439882c518828c2),(2,p 0x2184d62c631431892e520e44731439882c518828c2),(1,p 0x10b66316318a2a4a0e447314318824418820c2),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step141605 : Forces 17 181 17 [1,3,0,10,0,15,9,0,14,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step141606 : Forces 17 181 17 [1,3,16,10,0,15,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164879 : Forces 17 181 18 [1,3,0,10,16,15,9,0,14,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step164880 : Forces 17 181 18 [1,3,17,10,16,15,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164881 : Forces 17 181 18 [1,3,0,10,16,15,9,17,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step174819 : Forces 17 181 19 [1,3,0,10,16,15,9,0,14,8,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174820 : Forces 17 181 19 [1,3,18,10,16,15,9,0,14,8,12,17,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174821 : Forces 17 181 19 [1,3,0,10,16,15,9,18,14,8,12,17,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 40 ?_
  decide +kernel

theorem step174822 : Forces 17 181 19 [1,3,0,10,16,15,9,0,14,8,12,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step164882 : Forces 17 181 18 [1,3,0,10,16,15,9,0,14,8,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164883 : Forces 17 181 18 [1,3,0,10,16,15,9,0,14,8,12,0,17,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x74c62c631454941c420c24418820c2)] ?_
  decide +kernel

theorem step141607 : Forces 17 181 17 [1,3,0,10,16,15,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164882⟩, step164883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141608 : Forces 17 181 17 [1,3,0,10,0,15,9,16,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2184e62c631431891e39482c518828c2),(666,p 0x10b66316318a1e314824418820c2),(667,p 0xc630294a)] ?_
  decide +kernel

theorem step164884 : Forces 17 181 18 [1,3,0,10,0,15,9,0,14,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164885 : Forces 17 181 18 [1,3,17,10,0,15,9,0,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174823 : Forces 17 181 19 [1,3,0,10,17,15,9,0,14,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174824 : Forces 17 181 19 [1,3,18,10,17,15,9,0,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 28 ?_
  decide +kernel

theorem step174825 : Forces 17 181 19 [1,3,0,10,17,15,9,18,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 32 ?_
  decide +kernel

theorem step174826 : Forces 17 181 19 [1,3,0,10,17,15,9,0,14,8,12,16,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164886 : Forces 17 181 18 [1,3,0,10,17,15,9,0,14,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164887 : Forces 17 181 18 [1,3,0,10,0,15,9,17,14,8,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step164888 : Forces 17 181 18 [1,3,0,10,0,15,9,0,14,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141609 : Forces 17 181 17 [1,3,0,10,0,15,9,0,14,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164885⟩, True.intro⟩, step164886⟩, True.intro⟩, True.intro⟩, step164887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141610 : Forces 17 181 17 [1,3,0,10,0,15,9,0,14,8,12,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step112016 : Forces 17 181 16 [1,3,0,10,0,15,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141606⟩, True.intro⟩, step141607⟩, True.intro⟩, True.intro⟩, step141608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141609⟩, step141610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112017 : Forces 17 181 16 [1,3,0,10,0,0,9,15,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 10001 [(222,p 0x8613d8b1ac50c6249a239482c518828c2),(445,p 0x861358b18c50c6249a239482c518828c2),(333,p 0x42d98c58c62889e314824418820c2),(333,p 0x42d98c58c62889a294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step141611 : Forces 17 181 17 [1,3,0,10,0,0,9,0,14,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step141612 : Forces 17 181 17 [1,3,16,10,0,0,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141613 : Forces 17 181 17 [1,3,0,10,16,0,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831439882c518828c2),(555,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step164889 : Forces 17 181 18 [1,3,0,10,0,16,9,0,14,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164890 : Forces 17 181 18 [1,3,17,10,0,16,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step164891 : Forces 17 181 18 [1,3,0,10,17,16,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step174827 : Forces 17 181 19 [1,3,0,10,0,16,9,17,14,8,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174828 : Forces 17 181 19 [1,3,18,10,0,16,9,17,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174829 : Forces 17 181 19 [1,3,0,10,18,16,9,17,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 34 ?_
  decide +kernel

theorem step174830 : Forces 17 181 19 [1,3,0,10,0,16,9,17,14,8,12,15,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164892 : Forces 17 181 18 [1,3,0,10,0,16,9,17,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174828⟩, True.intro⟩, step174829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164893 : Forces 17 181 18 [1,3,0,10,0,16,9,0,14,8,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step141614 : Forces 17 181 17 [1,3,0,10,0,16,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164890⟩, True.intro⟩, step164891⟩, True.intro⟩, True.intro⟩, step164892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141615 : Forces 17 181 17 [1,3,0,10,0,0,9,16,14,8,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(392,p 0x2141ac1cd58d6a89a239482c518828c2),(196,p 0x10a0d60d6ac89e39482c518828c2),(785,p 0x84d6b089e294824418820c2),(1176,p 0x1a294a)] ?_
  decide +kernel

theorem step141616 : Forces 17 181 17 [1,3,0,10,0,0,9,0,14,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112018 : Forces 17 181 16 [1,3,0,10,0,0,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141612⟩, True.intro⟩, step141613⟩, step141614⟩, True.intro⟩, step141615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112019 : Forces 17 181 16 [1,3,0,10,0,0,9,0,14,8,12,0,15,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x109cc58d62863125ca41c89e39482c518828c2),(666,p 0x6cc62c631454941c89e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step89615 : Forces 17 181 15 [1,3,0,10,0,0,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112014⟩, True.intro⟩, step112015⟩, step112016⟩, True.intro⟩, step112017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112018⟩, step112019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112020 : Forces 17 181 16 [1,3,0,10,0,0,9,0,0,8,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step112021 : Forces 17 181 16 [1,3,15,10,0,0,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step141617 : Forces 17 181 17 [1,3,0,10,15,0,9,0,0,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e549314398834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e548314398834618830c2),(12,p 0x2141ac1cd58d6a8cae520e4c8314398834518828c2),(8,p 0x426b585d5250722398a24418820c2),(4,p 0x6b5a55121071e318a1c318818c2),(2,p 0x6b5a4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step141618 : Forces 17 181 17 [1,3,16,10,15,0,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step141619 : Forces 17 181 17 [1,3,0,10,15,16,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step141620 : Forces 17 181 17 [1,3,0,10,15,0,9,16,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step141621 : Forces 17 181 17 [1,3,0,10,15,0,9,0,16,8,12,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141622 : Forces 17 181 17 [1,3,0,10,15,0,9,0,0,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e549314398834618830c2),(4,p 0xcae5a0e548314398834618830c2),(12,p 0xcae520e4c8314398834518828c2),(8,p 0x5d5250722398a24418820c2),(4,p 0x55121071e318a1c318818c2),(2,p 0x4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step112022 : Forces 17 181 16 [1,3,0,10,15,0,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141618⟩, True.intro⟩, True.intro⟩, step141619⟩, True.intro⟩, step141620⟩, step141621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141623 : Forces 17 181 17 [1,3,0,10,0,15,9,0,0,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step141624 : Forces 17 181 17 [1,3,16,10,0,15,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step141625 : Forces 17 181 17 [1,3,0,10,16,15,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164894 : Forces 17 181 18 [1,3,0,10,0,15,9,16,0,8,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164895 : Forces 17 181 18 [1,3,17,10,0,15,9,16,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174831 : Forces 17 181 19 [1,3,0,10,17,15,9,16,0,8,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174832 : Forces 17 181 19 [1,3,18,10,17,15,9,16,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 0 4 4 6 32 ?_
  decide +kernel

theorem step174833 : Forces 17 181 19 [1,3,0,10,17,15,9,16,18,8,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174834 : Forces 17 181 19 [1,3,0,10,17,15,9,16,0,8,12,14,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164896 : Forces 17 181 18 [1,3,0,10,17,15,9,16,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164897 : Forces 17 181 18 [1,3,0,10,0,15,9,16,17,8,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step164898 : Forces 17 181 18 [1,3,0,10,0,15,9,16,0,8,12,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step141626 : Forces 17 181 17 [1,3,0,10,0,15,9,16,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164895⟩, True.intro⟩, step164896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141627 : Forces 17 181 17 [1,3,0,10,0,15,9,0,16,8,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141628 : Forces 17 181 17 [1,3,0,10,0,15,9,0,0,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112023 : Forces 17 181 16 [1,3,0,10,0,15,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141624⟩, True.intro⟩, step141625⟩, True.intro⟩, True.intro⟩, step141626⟩, step141627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141629 : Forces 17 181 17 [1,3,0,10,0,0,9,15,0,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step141630 : Forces 17 181 17 [1,3,16,10,0,0,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step141631 : Forces 17 181 17 [1,3,0,10,16,0,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164899 : Forces 17 181 18 [1,3,0,10,0,16,9,15,0,8,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164900 : Forces 17 181 18 [1,3,17,10,0,16,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174835 : Forces 17 181 19 [1,3,0,10,17,16,9,15,0,8,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177350 : Forces 17 181 20 [1,3,18,10,17,16,9,15,0,8,12,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a),(4,p 0x2141ac20d58d6a8c96940b49c524c),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c),(8,p 0x426b585ca4a04a4e),(4,p 0xd6b45252),(2,p 0xd6b44a52)] ?_
  decide +kernel

theorem step177351 : Forces 17 181 20 [1,3,18,10,17,16,9,15,19,8,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 12 34 ?_
  decide +kernel

theorem step177352 : Forces 17 181 20 [1,3,18,10,17,16,9,15,0,8,12,14,19,6,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step174836 : Forces 17 181 19 [1,3,18,10,17,16,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174837 : Forces 17 181 19 [1,3,0,10,17,16,9,15,18,8,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174838 : Forces 17 181 19 [1,3,0,10,17,16,9,15,0,8,12,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step164901 : Forces 17 181 18 [1,3,0,10,17,16,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164902 : Forces 17 181 18 [1,3,0,10,0,16,9,15,17,8,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step164903 : Forces 17 181 18 [1,3,0,10,0,16,9,15,0,8,12,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step141632 : Forces 17 181 17 [1,3,0,10,0,16,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164900⟩, True.intro⟩, step164901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141633 : Forces 17 181 17 [1,3,0,10,0,0,9,15,16,8,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141634 : Forces 17 181 17 [1,3,0,10,0,0,9,15,0,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step112024 : Forces 17 181 16 [1,3,0,10,0,0,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141630⟩, True.intro⟩, step141631⟩, step141632⟩, True.intro⟩, True.intro⟩, step141633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141635 : Forces 17 181 17 [1,3,0,10,0,0,9,0,15,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step141636 : Forces 17 181 17 [1,3,16,10,0,0,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step141637 : Forces 17 181 17 [1,3,0,10,16,0,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164904 : Forces 17 181 18 [1,3,0,10,0,16,9,0,15,8,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164905 : Forces 17 181 18 [1,3,17,10,0,16,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164906 : Forces 17 181 18 [1,3,0,10,17,16,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b565ca41c420c2c518828c2)] ?_
  decide +kernel

theorem step164907 : Forces 17 181 18 [1,3,0,10,0,16,9,17,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step164908 : Forces 17 181 18 [1,3,0,10,0,16,9,0,15,8,12,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step141638 : Forces 17 181 17 [1,3,0,10,0,16,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164905⟩, True.intro⟩, step164906⟩, True.intro⟩, True.intro⟩, step164907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141639 : Forces 17 181 17 [1,3,0,10,0,0,9,16,15,8,12,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d60d6ac89e39482c518828c2)] ?_
  decide +kernel

theorem step141640 : Forces 17 181 17 [1,3,0,10,0,0,9,0,15,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41caa6394834618830c2),(4,p 0x5cb41caa2394834618830c2),(12,p 0x5ca41c9a2394834518828c2),(8,p 0x54941c89e294824418820c2),(4,p 0x1121071e314a1c318818c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step112025 : Forces 17 181 16 [1,3,0,10,0,0,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141636⟩, True.intro⟩, step141637⟩, step141638⟩, True.intro⟩, step141639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112026 : Forces 17 181 16 [1,3,0,10,0,0,9,0,0,8,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89616 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112021⟩, True.intro⟩, step112022⟩, step112023⟩, True.intro⟩, step112024⟩, step112025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89617 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71580 : Forces 17 181 14 [1,3,0,10,0,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89611⟩, True.intro⟩, step89612⟩, step89613⟩, True.intro⟩, step89614⟩, step89615⟩, True.intro⟩, True.intro⟩, step89616⟩, step89617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53285 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71580
  decide +kernel

end Pure17L181
