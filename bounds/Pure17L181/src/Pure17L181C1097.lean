import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90402 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step90403 : Forces 17 181 15 [1,3,14,10,0,0,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step113714 : Forces 17 181 16 [1,3,0,10,14,0,9,0,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step113715 : Forces 17 181 16 [1,3,15,10,14,0,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step113716 : Forces 17 181 16 [1,3,0,10,14,15,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step113717 : Forces 17 181 16 [1,3,0,10,14,0,9,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step144131 : Forces 17 181 17 [1,3,0,10,14,0,9,0,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144132 : Forces 17 181 17 [1,3,16,10,14,0,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166859 : Forces 17 181 18 [1,3,0,10,14,16,9,0,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166860 : Forces 17 181 18 [1,3,17,10,14,16,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step175651 : Forces 17 181 19 [1,3,0,10,14,16,9,17,15,12,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step175652 : Forces 17 181 19 [1,3,18,10,14,16,9,17,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 7 9 32 ?_
  decide +kernel

theorem step175653 : Forces 17 181 19 [1,3,0,10,14,16,9,17,15,12,8,18,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step175654 : Forces 17 181 19 [1,3,0,10,14,16,9,17,15,12,8,0,18,6,5,2] [] Required := by
  refine collision 3 5 12 14 24 ?_
  decide +kernel

theorem step166861 : Forces 17 181 18 [1,3,0,10,14,16,9,17,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175653⟩, step175654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166862 : Forces 17 181 18 [1,3,0,10,14,16,9,0,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step166863 : Forces 17 181 18 [1,3,0,10,14,16,9,0,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144133 : Forces 17 181 17 [1,3,0,10,14,16,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166862⟩, step166863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166864 : Forces 17 181 18 [1,3,0,10,14,0,9,16,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166865 : Forces 17 181 18 [1,3,17,10,14,0,9,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166866 : Forces 17 181 18 [1,3,0,10,14,17,9,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step166867 : Forces 17 181 18 [1,3,0,10,14,0,9,16,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step166868 : Forces 17 181 18 [1,3,0,10,14,0,9,16,15,12,8,0,17,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x10a0c58d62863124c831439882c518828c2),(1177,p 0x19318b1e318a24318818c2)] ?_
  decide +kernel

theorem step144134 : Forces 17 181 17 [1,3,0,10,14,0,9,16,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166865⟩, True.intro⟩, True.intro⟩, step166866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166867⟩, step166868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144135 : Forces 17 181 17 [1,3,0,10,14,0,9,0,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step144136 : Forces 17 181 17 [1,3,0,10,14,0,9,0,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113718 : Forces 17 181 16 [1,3,0,10,14,0,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144132⟩, True.intro⟩, True.intro⟩, step144133⟩, True.intro⟩, step144134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144135⟩, step144136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113719 : Forces 17 181 16 [1,3,0,10,14,0,9,0,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac20d58d6a8cae5a0e4c8314398834618830c2),(435,p 0x10a0d60e6accae520e44831439882c518828c2),(869,p 0x990840631818c6),(435,p 0x4c8420318c)] ?_
  decide +kernel

theorem step113720 : Forces 17 181 16 [1,3,0,10,14,0,9,0,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x10a0c58d628cae5a0e4c8314398834518828c2),(517,p 0x3263165d321071e318a24418820c2),(345,p 0x264210)] ?_
  decide +kernel

theorem step90404 : Forces 17 181 15 [1,3,0,10,14,0,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113715⟩, True.intro⟩, True.intro⟩, step113716⟩, True.intro⟩, step113717⟩, step113718⟩, True.intro⟩, True.intro⟩, step113719⟩, step113720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113721 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113722 : Forces 17 181 16 [1,3,15,10,0,14,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420294a)] ?_
  decide +kernel

theorem step113723 : Forces 17 181 16 [1,3,0,10,15,14,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x2185062c83146592d0716830941442083c718838c2),(1,p 0x85b318b18c5174c941c420c24418820c2)] ?_
  decide +kernel

theorem step144137 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144138 : Forces 17 181 17 [1,3,16,10,0,14,9,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166869 : Forces 17 181 18 [1,3,0,10,16,14,9,15,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step166870 : Forces 17 181 18 [1,3,17,10,16,14,9,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step175655 : Forces 17 181 19 [1,3,0,10,16,14,9,15,17,12,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step175656 : Forces 17 181 19 [1,3,18,10,16,14,9,15,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 2 5 7 10 44 ?_
  decide +kernel

theorem step175657 : Forces 17 181 19 [1,3,0,10,16,14,9,15,17,12,8,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step175658 : Forces 17 181 19 [1,3,0,10,16,14,9,15,17,12,8,0,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step166871 : Forces 17 181 18 [1,3,0,10,16,14,9,15,17,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175657⟩, step175658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166872 : Forces 17 181 18 [1,3,0,10,16,14,9,15,0,12,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938b4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step166873 : Forces 17 181 18 [1,3,0,10,16,14,9,15,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144139 : Forces 17 181 17 [1,3,0,10,16,14,9,15,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166871⟩, True.intro⟩, True.intro⟩, step166872⟩, step166873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166874 : Forces 17 181 18 [1,3,0,10,0,14,9,15,16,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166875 : Forces 17 181 18 [1,3,17,10,0,14,9,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166876 : Forces 17 181 18 [1,3,0,10,17,14,9,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step175659 : Forces 17 181 19 [1,3,0,10,0,14,9,15,16,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175660 : Forces 17 181 19 [1,3,18,10,0,14,9,15,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 10 28 ?_
  decide +kernel

theorem step175661 : Forces 17 181 19 [1,3,0,10,18,14,9,15,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 28 ?_
  decide +kernel

theorem step175662 : Forces 17 181 19 [1,3,0,10,0,14,9,15,16,12,8,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166877 : Forces 17 181 18 [1,3,0,10,0,14,9,15,16,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175660⟩, True.intro⟩, step175661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166878 : Forces 17 181 18 [1,3,0,10,0,14,9,15,16,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step144140 : Forces 17 181 17 [1,3,0,10,0,14,9,15,16,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166875⟩, True.intro⟩, step166876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166877⟩, step166878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144141 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144142 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x85062c731464b4a05a4e252622414834618830c2),(1,p 0x85062c6b145cb4a0524e252622394834518828c2),(1,p 0xc98c59525281a294824418820c2)] ?_
  decide +kernel

theorem step113724 : Forces 17 181 16 [1,3,0,10,0,14,9,15,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144138⟩, True.intro⟩, step144139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144140⟩, True.intro⟩, True.intro⟩, step144141⟩, step144142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144143 : Forces 17 181 17 [1,3,0,10,0,14,9,0,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144144 : Forces 17 181 17 [1,3,16,10,0,14,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166879 : Forces 17 181 18 [1,3,0,10,16,14,9,0,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166880 : Forces 17 181 18 [1,3,17,10,16,14,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166881 : Forces 17 181 18 [1,3,0,10,16,14,9,17,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step175663 : Forces 17 181 19 [1,3,0,10,16,14,9,0,15,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175664 : Forces 17 181 19 [1,3,18,10,16,14,9,0,15,12,8,17,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x39ad22420e)] ?_
  decide +kernel

theorem step175665 : Forces 17 181 19 [1,3,0,10,16,14,9,18,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step175666 : Forces 17 181 19 [1,3,0,10,16,14,9,0,15,12,8,17,18,6,5,2] [] Required := by
  refine collision 8 11 11 13 35 ?_
  decide +kernel

theorem step166882 : Forces 17 181 18 [1,3,0,10,16,14,9,0,15,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166883 : Forces 17 181 18 [1,3,0,10,16,14,9,0,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144145 : Forces 17 181 17 [1,3,0,10,16,14,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166882⟩, step166883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166884 : Forces 17 181 18 [1,3,0,10,0,14,9,16,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166885 : Forces 17 181 18 [1,3,17,10,0,14,9,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166886 : Forces 17 181 18 [1,3,0,10,17,14,9,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step166887 : Forces 17 181 18 [1,3,0,10,0,14,9,16,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step166888 : Forces 17 181 18 [1,3,0,10,0,14,9,16,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step144146 : Forces 17 181 17 [1,3,0,10,0,14,9,16,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166885⟩, True.intro⟩, step166886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166887⟩, step166888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166889 : Forces 17 181 18 [1,3,0,10,0,14,9,0,15,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166890 : Forces 17 181 18 [1,3,17,10,0,14,9,0,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166891 : Forces 17 181 18 [1,3,0,10,17,14,9,0,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step175667 : Forces 17 181 19 [1,3,0,10,0,14,9,17,15,12,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175668 : Forces 17 181 19 [1,3,18,10,0,14,9,17,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 7 9 32 ?_
  decide +kernel

theorem step175669 : Forces 17 181 19 [1,3,0,10,18,14,9,17,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step175670 : Forces 17 181 19 [1,3,0,10,0,14,9,17,15,12,8,16,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step166892 : Forces 17 181 18 [1,3,0,10,0,14,9,17,15,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175668⟩, True.intro⟩, step175669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166893 : Forces 17 181 18 [1,3,0,10,0,14,9,0,15,12,8,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step144147 : Forces 17 181 17 [1,3,0,10,0,14,9,0,15,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166890⟩, True.intro⟩, step166891⟩, True.intro⟩, True.intro⟩, step166892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144148 : Forces 17 181 17 [1,3,0,10,0,14,9,0,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113725 : Forces 17 181 16 [1,3,0,10,0,14,9,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144144⟩, True.intro⟩, step144145⟩, True.intro⟩, True.intro⟩, step144146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144147⟩, step144148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113726 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113727 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(469,p 0x10a0c58e628cae5a0e25062239482c518828c2),(625,p 0x3263165d321071a294824318818c2),(1094,p 0x32631655121071a29481c318818c2),(156,p 0x4c8420294a)] ?_
  decide +kernel

theorem step90405 : Forces 17 181 15 [1,3,0,10,0,14,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113722⟩, True.intro⟩, step113723⟩, True.intro⟩, True.intro⟩, step113724⟩, step113725⟩, True.intro⟩, True.intro⟩, step113726⟩, step113727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113728 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step113729 : Forces 17 181 16 [1,3,15,10,0,0,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step144149 : Forces 17 181 17 [1,3,0,10,15,0,9,14,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144150 : Forces 17 181 17 [1,3,16,10,15,0,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144151 : Forces 17 181 17 [1,3,0,10,15,16,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step166894 : Forces 17 181 18 [1,3,0,10,15,0,9,14,16,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166895 : Forces 17 181 18 [1,3,17,10,15,0,9,14,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166896 : Forces 17 181 18 [1,3,0,10,15,17,9,14,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step166897 : Forces 17 181 18 [1,3,0,10,15,0,9,14,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step166898 : Forces 17 181 18 [1,3,0,10,15,0,9,14,16,12,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144152 : Forces 17 181 17 [1,3,0,10,15,0,9,14,16,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166895⟩, True.intro⟩, True.intro⟩, step166896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166897⟩, step166898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166899 : Forces 17 181 18 [1,3,0,10,15,0,9,14,0,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step166900 : Forces 17 181 18 [1,3,17,10,15,0,9,14,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step175671 : Forces 17 181 19 [1,3,0,10,15,17,9,14,0,12,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175672 : Forces 17 181 19 [1,3,18,10,15,17,9,14,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 4 6 32 ?_
  decide +kernel

theorem step175673 : Forces 17 181 19 [1,3,0,10,15,17,9,14,18,12,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 32 ?_
  decide +kernel

theorem step175674 : Forces 17 181 19 [1,3,0,10,15,17,9,14,0,12,8,16,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step166901 : Forces 17 181 18 [1,3,0,10,15,17,9,14,0,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175675 : Forces 17 181 19 [1,3,0,10,15,0,9,14,17,12,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step175676 : Forces 17 181 19 [1,3,18,10,15,0,9,14,17,12,8,16,0,6,5,2] [] Required := by
  refine collision 2 5 7 10 43 ?_
  decide +kernel

theorem step175677 : Forces 17 181 19 [1,3,0,10,15,18,9,14,17,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 43 ?_
  decide +kernel

theorem step175678 : Forces 17 181 19 [1,3,0,10,15,0,9,14,17,12,8,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166902 : Forces 17 181 18 [1,3,0,10,15,0,9,14,17,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175676⟩, True.intro⟩, True.intro⟩, step175677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166903 : Forces 17 181 18 [1,3,0,10,15,0,9,14,0,12,8,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144153 : Forces 17 181 17 [1,3,0,10,15,0,9,14,0,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166900⟩, True.intro⟩, True.intro⟩, step166901⟩, True.intro⟩, True.intro⟩, step166902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144154 : Forces 17 181 17 [1,3,0,10,15,0,9,14,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(303,p 0x85062c731464b4a05a4e4c8314418834618830c2),(606,p 0x84e62c63145cb4a0524e44731439882c518828c2),(152,p 0xc98c59525281e318a24418820c2),(1363,p 0x94a4318c)] ?_
  decide +kernel

theorem step113730 : Forces 17 181 16 [1,3,0,10,15,0,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144150⟩, True.intro⟩, True.intro⟩, step144151⟩, True.intro⟩, True.intro⟩, step144152⟩, True.intro⟩, True.intro⟩, step144153⟩, step144154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144155 : Forces 17 181 17 [1,3,0,10,0,15,9,14,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144156 : Forces 17 181 17 [1,3,16,10,0,15,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166904 : Forces 17 181 18 [1,3,0,10,16,15,9,14,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step166905 : Forces 17 181 18 [1,3,17,10,16,15,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166906 : Forces 17 181 18 [1,3,0,10,16,15,9,14,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step175679 : Forces 17 181 19 [1,3,0,10,16,15,9,14,0,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175680 : Forces 17 181 19 [1,3,18,10,16,15,9,14,0,12,8,17,0,6,5,2] [] Required := by
  refine collision 1 4 4 6 31 ?_
  decide +kernel

theorem step175681 : Forces 17 181 19 [1,3,0,10,16,15,9,14,18,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step175682 : Forces 17 181 19 [1,3,0,10,16,15,9,14,0,12,8,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step166907 : Forces 17 181 18 [1,3,0,10,16,15,9,14,0,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166908 : Forces 17 181 18 [1,3,0,10,16,15,9,14,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144157 : Forces 17 181 17 [1,3,0,10,16,15,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166906⟩, True.intro⟩, True.intro⟩, step166907⟩, step166908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166909 : Forces 17 181 18 [1,3,0,10,0,15,9,14,16,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166910 : Forces 17 181 18 [1,3,17,10,0,15,9,14,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166911 : Forces 17 181 18 [1,3,0,10,17,15,9,14,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step175683 : Forces 17 181 19 [1,3,0,10,0,15,9,14,16,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175684 : Forces 17 181 19 [1,3,18,10,0,15,9,14,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 10 28 ?_
  decide +kernel

theorem step175685 : Forces 17 181 19 [1,3,0,10,18,15,9,14,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 28 ?_
  decide +kernel

theorem step175686 : Forces 17 181 19 [1,3,0,10,0,15,9,14,16,12,8,17,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step166912 : Forces 17 181 18 [1,3,0,10,0,15,9,14,16,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175684⟩, True.intro⟩, step175685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166913 : Forces 17 181 18 [1,3,0,10,0,15,9,14,16,12,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144158 : Forces 17 181 17 [1,3,0,10,0,15,9,14,16,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166910⟩, True.intro⟩, step166911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166912⟩, step166913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144159 : Forces 17 181 17 [1,3,0,10,0,15,9,14,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144160 : Forces 17 181 17 [1,3,0,10,0,15,9,14,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step113731 : Forces 17 181 16 [1,3,0,10,0,15,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144156⟩, True.intro⟩, step144157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144158⟩, True.intro⟩, True.intro⟩, step144159⟩, step144160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144161 : Forces 17 181 17 [1,3,0,10,0,0,9,14,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620aa6394834618830c2),(4,p 0x861418b1ac50c624aa2394834618830c2),(12,p 0x861398b1ac50c6249a2394834518828c2),(8,p 0x42d98c58c62889e294824418820c2),(4,p 0x6d9318b1e314a1c318818c2),(2,p 0x1b318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step144162 : Forces 17 181 17 [1,3,16,10,0,0,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166914 : Forces 17 181 18 [1,3,0,10,16,0,9,14,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166915 : Forces 17 181 18 [1,3,17,10,16,0,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166916 : Forces 17 181 18 [1,3,0,10,16,17,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step175687 : Forces 17 181 19 [1,3,0,10,16,0,9,14,15,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step175688 : Forces 17 181 19 [1,3,18,10,16,0,9,14,15,12,8,17,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0xe6b4398c)] ?_
  decide +kernel

theorem step175689 : Forces 17 181 19 [1,3,0,10,16,18,9,14,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step175690 : Forces 17 181 19 [1,3,0,10,16,0,9,14,15,12,8,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166917 : Forces 17 181 18 [1,3,0,10,16,0,9,14,15,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175688⟩, True.intro⟩, True.intro⟩, step175689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166918 : Forces 17 181 18 [1,3,0,10,16,0,9,14,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144163 : Forces 17 181 17 [1,3,0,10,16,0,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166915⟩, True.intro⟩, True.intro⟩, step166916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166917⟩, step166918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166919 : Forces 17 181 18 [1,3,0,10,0,16,9,14,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166920 : Forces 17 181 18 [1,3,17,10,0,16,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166921 : Forces 17 181 18 [1,3,0,10,17,16,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step166922 : Forces 17 181 18 [1,3,0,10,0,16,9,14,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step166923 : Forces 17 181 18 [1,3,0,10,0,16,9,14,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144164 : Forces 17 181 17 [1,3,0,10,0,16,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166920⟩, True.intro⟩, step166921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166922⟩, step166923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166924 : Forces 17 181 18 [1,3,0,10,0,0,9,14,15,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8aa6394834618830c2),(4,p 0x2141ac20d58d6a8aa2394834618830c2),(12,p 0x2141ac1cd58d6a89a2394834518828c2),(8,p 0x84d6b089e294824418820c2),(4,p 0x35ad1e314a1c318818c2),(2,p 0x35ad1a294a1c318818c2)] ?_
  decide +kernel

theorem step166925 : Forces 17 181 18 [1,3,17,10,0,0,9,14,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166926 : Forces 17 181 18 [1,3,0,10,17,0,9,14,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step166927 : Forces 17 181 18 [1,3,0,10,0,17,9,14,15,12,8,16,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b0835635aa2239482c518828c2),(4,p 0x2135ac1a294824418820c2)] ?_
  decide +kernel

theorem step166928 : Forces 17 181 18 [1,3,0,10,0,0,9,14,15,12,8,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144165 : Forces 17 181 17 [1,3,0,10,0,0,9,14,15,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166925⟩, True.intro⟩, step166926⟩, step166927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144166 : Forces 17 181 17 [1,3,0,10,0,0,9,14,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113732 : Forces 17 181 16 [1,3,0,10,0,0,9,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144162⟩, True.intro⟩, step144163⟩, step144164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144165⟩, step144166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113733 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step113734 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0c58e628c96940b49c9a2394834518828c2),(1,p 0x3263165494a079a294824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step90406 : Forces 17 181 15 [1,3,0,10,0,0,9,14,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113729⟩, True.intro⟩, step113730⟩, step113731⟩, True.intro⟩, True.intro⟩, step113732⟩, True.intro⟩, True.intro⟩, step113733⟩, step113734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113735 : Forces 17 181 16 [1,3,0,10,0,0,9,0,14,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step113736 : Forces 17 181 16 [1,3,15,10,0,0,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step144167 : Forces 17 181 17 [1,3,0,10,15,0,9,0,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144168 : Forces 17 181 17 [1,3,16,10,15,0,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144169 : Forces 17 181 17 [1,3,0,10,15,16,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step144170 : Forces 17 181 17 [1,3,0,10,15,0,9,16,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step166929 : Forces 17 181 18 [1,3,0,10,15,0,9,0,14,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step166930 : Forces 17 181 18 [1,3,17,10,15,0,9,0,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166931 : Forces 17 181 18 [1,3,0,10,15,17,9,0,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step166932 : Forces 17 181 18 [1,3,0,10,15,0,9,17,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step166933 : Forces 17 181 18 [1,3,0,10,15,0,9,0,14,12,8,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step144171 : Forces 17 181 17 [1,3,0,10,15,0,9,0,14,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166930⟩, True.intro⟩, True.intro⟩, step166931⟩, True.intro⟩, step166932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144172 : Forces 17 181 17 [1,3,0,10,15,0,9,0,14,12,8,0,16,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x85062c6b1431892e520e4c8314398834518828c2),(517,p 0xc98c59321071e318a24418820c2)] ?_
  decide +kernel

theorem step113737 : Forces 17 181 16 [1,3,0,10,15,0,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144168⟩, True.intro⟩, True.intro⟩, step144169⟩, True.intro⟩, step144170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144171⟩, step144172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144173 : Forces 17 181 17 [1,3,0,10,0,15,9,0,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144174 : Forces 17 181 17 [1,3,16,10,0,15,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144175 : Forces 17 181 17 [1,3,0,10,16,15,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step166934 : Forces 17 181 18 [1,3,0,10,0,15,9,16,14,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166935 : Forces 17 181 18 [1,3,17,10,0,15,9,16,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166936 : Forces 17 181 18 [1,3,0,10,17,15,9,16,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step166937 : Forces 17 181 18 [1,3,0,10,0,15,9,16,14,12,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step166938 : Forces 17 181 18 [1,3,0,10,0,15,9,16,14,12,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144176 : Forces 17 181 17 [1,3,0,10,0,15,9,16,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166935⟩, True.intro⟩, step166936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166937⟩, step166938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144177 : Forces 17 181 17 [1,3,0,10,0,15,9,0,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144178 : Forces 17 181 17 [1,3,0,10,0,15,9,0,14,12,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(625,p 0x85062c731431892e5a0e250622394834618830c2),(417,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step113738 : Forces 17 181 16 [1,3,0,10,0,15,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144174⟩, True.intro⟩, step144175⟩, True.intro⟩, True.intro⟩, step144176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144177⟩, step144178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144179 : Forces 17 181 17 [1,3,0,10,0,0,9,15,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620aa6394834618830c2),(4,p 0x861418b1ac50c624aa2394834618830c2),(12,p 0x861398b1ac50c6249a2394834518828c2),(8,p 0x42d98c58c62889e294824418820c2),(4,p 0x6d9318b1e314a1c318818c2),(2,p 0x1b318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step144180 : Forces 17 181 17 [1,3,16,10,0,0,9,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144181 : Forces 17 181 17 [1,3,0,10,16,0,9,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step166939 : Forces 17 181 18 [1,3,0,10,0,16,9,15,14,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166940 : Forces 17 181 18 [1,3,17,10,0,16,9,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step175691 : Forces 17 181 19 [1,3,0,10,17,16,9,15,14,12,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step175692 : Forces 17 181 19 [1,3,18,10,17,16,9,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 49 ?_
  decide +kernel

theorem step175693 : Forces 17 181 19 [1,3,0,10,17,16,9,15,14,12,8,18,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175694 : Forces 17 181 19 [1,3,0,10,17,16,9,15,14,12,8,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166941 : Forces 17 181 18 [1,3,0,10,17,16,9,15,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175693⟩, step175694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166942 : Forces 17 181 18 [1,3,0,10,0,16,9,15,14,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step166943 : Forces 17 181 18 [1,3,0,10,0,16,9,15,14,12,8,0,17,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x85062c6b1431892239482c518828c2),(4,p 0x3a6316318a1e314824418820c2)] ?_
  decide +kernel

theorem step144182 : Forces 17 181 17 [1,3,0,10,0,16,9,15,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166940⟩, True.intro⟩, step166941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166942⟩, step166943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144183 : Forces 17 181 17 [1,3,0,10,0,0,9,15,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144184 : Forces 17 181 17 [1,3,0,10,0,0,9,15,14,12,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113739 : Forces 17 181 16 [1,3,0,10,0,0,9,15,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144180⟩, True.intro⟩, step144181⟩, step144182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144183⟩, step144184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144185 : Forces 17 181 17 [1,3,0,10,0,0,9,0,14,12,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step144186 : Forces 17 181 17 [1,3,16,10,0,0,9,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144187 : Forces 17 181 17 [1,3,0,10,16,0,9,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step166944 : Forces 17 181 18 [1,3,0,10,0,16,9,0,14,12,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166945 : Forces 17 181 18 [1,3,17,10,0,16,9,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step175695 : Forces 17 181 19 [1,3,0,10,17,16,9,0,14,12,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175696 : Forces 17 181 19 [1,3,18,10,17,16,9,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 49 ?_
  decide +kernel

theorem step175697 : Forces 17 181 19 [1,3,0,10,17,16,9,18,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 52 ?_
  decide +kernel

theorem step175698 : Forces 17 181 19 [1,3,0,10,17,16,9,0,14,12,8,15,18,6,5,2] [] Required := by
  refine collision 4 6 11 13 33 ?_
  decide +kernel

theorem step166946 : Forces 17 181 18 [1,3,0,10,17,16,9,0,14,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166947 : Forces 17 181 18 [1,3,0,10,0,16,9,17,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step166948 : Forces 17 181 18 [1,3,0,10,0,16,9,0,14,12,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step144188 : Forces 17 181 17 [1,3,0,10,0,16,9,0,14,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166945⟩, True.intro⟩, step166946⟩, True.intro⟩, True.intro⟩, step166947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144189 : Forces 17 181 17 [1,3,0,10,0,0,9,16,14,12,8,15,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58d6a89a239482c518828c2),(238,p 0xf6b479a294824418820c2),(2143,p 0x34529418c6)] ?_
  decide +kernel

theorem step144190 : Forces 17 181 17 [1,3,0,10,0,0,9,0,14,12,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41caa6394834618830c2),(4,p 0x5cb41caa2394834618830c2),(12,p 0x5ca41c9a2394834518828c2),(8,p 0x54941c89e294824418820c2),(4,p 0x1121071e314a1c318818c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step113740 : Forces 17 181 16 [1,3,0,10,0,0,9,0,14,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144186⟩, True.intro⟩, step144187⟩, step144188⟩, True.intro⟩, step144189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113741 : Forces 17 181 16 [1,3,0,10,0,0,9,0,14,12,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90407 : Forces 17 181 15 [1,3,0,10,0,0,9,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113736⟩, True.intro⟩, step113737⟩, step113738⟩, True.intro⟩, step113739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113740⟩, step113741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113742 : Forces 17 181 16 [1,3,0,10,0,0,9,0,0,12,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step113743 : Forces 17 181 16 [1,3,15,10,0,0,9,0,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step113744 : Forces 17 181 16 [1,3,0,10,15,0,9,0,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac20d58d6a8cae5a0e4c8314398834618830c2),(435,p 0x10a0d60e6accae520e44831439882c518828c2),(869,p 0x990840631818c6),(435,p 0x4c8420318c)] ?_
  decide +kernel

theorem step144191 : Forces 17 181 17 [1,3,0,10,0,15,9,0,0,12,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step144192 : Forces 17 181 17 [1,3,16,10,0,15,9,0,0,12,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144193 : Forces 17 181 17 [1,3,0,10,16,15,9,0,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step166949 : Forces 17 181 18 [1,3,0,10,0,15,9,16,0,12,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step166950 : Forces 17 181 18 [1,3,17,10,0,15,9,16,0,12,8,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166951 : Forces 17 181 18 [1,3,0,10,17,15,9,16,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step175699 : Forces 17 181 19 [1,3,0,10,0,15,9,16,17,12,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175700 : Forces 17 181 19 [1,3,18,10,0,15,9,16,17,12,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175701 : Forces 17 181 19 [1,3,0,10,18,15,9,16,17,12,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 33 ?_
  decide +kernel

theorem step175702 : Forces 17 181 19 [1,3,0,10,0,15,9,16,17,12,8,14,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step166952 : Forces 17 181 18 [1,3,0,10,0,15,9,16,17,12,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175700⟩, True.intro⟩, step175701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166953 : Forces 17 181 18 [1,3,0,10,0,15,9,16,0,12,8,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step144194 : Forces 17 181 17 [1,3,0,10,0,15,9,16,0,12,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166950⟩, True.intro⟩, step166951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166954 : Forces 17 181 18 [1,3,0,10,0,15,9,0,16,12,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166955 : Forces 17 181 18 [1,3,17,10,0,15,9,0,16,12,8,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166956 : Forces 17 181 18 [1,3,0,10,17,15,9,0,16,12,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8b968389418420a34618830c2),(1429,p 0x842018c6)] ?_
  decide +kernel

theorem step175703 : Forces 17 181 19 [1,3,0,10,0,15,9,17,16,12,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175704 : Forces 17 181 19 [1,3,18,10,0,15,9,17,16,12,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175705 : Forces 17 181 19 [1,3,0,10,18,15,9,17,16,12,8,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 28 ?_
  decide +kernel

theorem step175706 : Forces 17 181 19 [1,3,0,10,0,15,9,17,16,12,8,14,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step166957 : Forces 17 181 18 [1,3,0,10,0,15,9,17,16,12,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175704⟩, True.intro⟩, step175705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166958 : Forces 17 181 18 [1,3,0,10,0,15,9,0,16,12,8,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step144195 : Forces 17 181 17 [1,3,0,10,0,15,9,0,16,12,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166955⟩, True.intro⟩, step166956⟩, True.intro⟩, True.intro⟩, step166957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144196 : Forces 17 181 17 [1,3,0,10,0,15,9,0,0,12,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113745 : Forces 17 181 16 [1,3,0,10,0,15,9,0,0,12,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144192⟩, True.intro⟩, step144193⟩, True.intro⟩, True.intro⟩, step144194⟩, step144195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113746 : Forces 17 181 16 [1,3,0,10,0,0,9,15,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step113747 : Forces 17 181 16 [1,3,0,10,0,0,9,0,15,12,8,14,0,6,5,2] [] Required := by
  refine priced 10001 [(682,p 0x10a0d6106ac6b545cb41c9a2394834518828c2),(227,p 0x426b584c841c79a294824418820c2),(1818,p 0x421034529418c6)] ?_
  decide +kernel

theorem step113748 : Forces 17 181 16 [1,3,0,10,0,0,9,0,0,12,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41caa6394834618830c2),(4,p 0x195cb41caa2394834618830c2),(12,p 0x195ca41c9a2394834518828c2),(8,p 0x1754941c89e294824418820c2),(4,p 0x55121071e314a1c318818c2),(2,p 0x1321081a294a1c318818c2)] ?_
  decide +kernel

theorem step90408 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,12,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113743⟩, True.intro⟩, step113744⟩, step113745⟩, True.intro⟩, step113746⟩, step113747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90409 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71679 : Forces 17 181 14 [1,3,0,10,0,0,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90403⟩, True.intro⟩, step90404⟩, step90405⟩, True.intro⟩, step90406⟩, step90407⟩, True.intro⟩, True.intro⟩, step90408⟩, step90409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53600 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71679
  decide +kernel

theorem step53601 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 9995 [(93,p 0x8506b0835685b64c41cba641483c718838c2),(31,p 0x8506b0835675964b41caa641483c618830c2),(466,p 0x8506b083566595ca41c9a2394834518828c2),(217,p 0x8506b07b566595ca41c9a239482c518828c2),(528,p 0x5d321081a294a1c318818c2),(590,p 0x154c8420318c)] ?_
  decide +kernel

theorem step53602 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10001 [(205,p 0x4283167595cb41c9a2394834518828c2),(343,p 0x427b166575ca41c9a2394834518828c2),(205,p 0x427b166575ca41c9a239482c518828c2),(137,p 0x36631665754941c89e314824418820c2),(172,p 0x36631665754941c89e294824418820c2),(137,p 0x3663165d74c841c79e294824418820c2),(411,p 0x4a52)] ?_
  decide +kernel

end Pure17L181
