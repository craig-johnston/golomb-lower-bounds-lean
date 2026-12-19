import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88178 : Forces 17 181 15 [1,3,0,10,0,0,8,0,0,9,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step88179 : Forces 17 181 15 [1,3,14,10,0,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step109003 : Forces 17 181 16 [1,3,0,10,14,0,8,0,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109004 : Forces 17 181 16 [1,3,15,10,14,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step137465 : Forces 17 181 17 [1,3,0,10,14,15,8,0,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step137466 : Forces 17 181 17 [1,3,16,10,14,15,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 6 29 ?_
  decide +kernel

theorem step137467 : Forces 17 181 17 [1,3,0,10,14,15,8,16,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step137468 : Forces 17 181 17 [1,3,0,10,14,15,8,0,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step137469 : Forces 17 181 17 [1,3,0,10,14,15,8,0,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step137470 : Forces 17 181 17 [1,3,0,10,14,15,8,0,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109005 : Forces 17 181 16 [1,3,0,10,14,15,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137467⟩, step137468⟩, True.intro⟩, True.intro⟩, step137469⟩, step137470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137471 : Forces 17 181 17 [1,3,0,10,14,0,8,15,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137472 : Forces 17 181 17 [1,3,16,10,14,0,8,15,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step137473 : Forces 17 181 17 [1,3,0,10,14,16,8,15,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step137474 : Forces 17 181 17 [1,3,0,10,14,0,8,15,16,9,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step137475 : Forces 17 181 17 [1,3,0,10,14,0,8,15,0,9,12,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5664b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step137476 : Forces 17 181 17 [1,3,0,10,14,0,8,15,0,9,12,0,16,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x85062c731464b4a05a4e548314418834618830c2),(667,p 0x84d62c63145cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step109006 : Forces 17 181 16 [1,3,0,10,14,0,8,15,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137472⟩, True.intro⟩, True.intro⟩, step137473⟩, True.intro⟩, True.intro⟩, step137474⟩, True.intro⟩, True.intro⟩, step137475⟩, step137476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109007 : Forces 17 181 16 [1,3,0,10,14,0,8,0,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step109008 : Forces 17 181 16 [1,3,0,10,14,0,8,0,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 5001 [(96,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(385,p 0x10a0d60d6accae520e44831439882c518828c2),(96,p 0x990840631818c6),(96,p 0x94a4318c)] ?_
  decide +kernel

theorem step109009 : Forces 17 181 16 [1,3,0,10,14,0,8,0,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88180 : Forces 17 181 15 [1,3,0,10,14,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109004⟩, True.intro⟩, True.intro⟩, step109005⟩, True.intro⟩, step109006⟩, step109007⟩, True.intro⟩, True.intro⟩, step109008⟩, step109009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109010 : Forces 17 181 16 [1,3,0,10,0,14,8,0,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109011 : Forces 17 181 16 [1,3,15,10,0,14,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420294a)] ?_
  decide +kernel

theorem step109012 : Forces 17 181 16 [1,3,0,10,15,14,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x2185062c83146592d0714830941442083c718838c2),(1,p 0x85b318b18c51754941c420c24418820c2)] ?_
  decide +kernel

theorem step137477 : Forces 17 181 17 [1,3,0,10,0,14,8,15,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step137478 : Forces 17 181 17 [1,3,16,10,0,14,8,15,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step137479 : Forces 17 181 17 [1,3,0,10,16,14,8,15,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step137480 : Forces 17 181 17 [1,3,0,10,0,14,8,15,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step137481 : Forces 17 181 17 [1,3,0,10,0,14,8,15,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step137482 : Forces 17 181 17 [1,3,0,10,0,14,8,15,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109013 : Forces 17 181 16 [1,3,0,10,0,14,8,15,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137478⟩, True.intro⟩, step137479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137480⟩, True.intro⟩, True.intro⟩, step137481⟩, step137482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137483 : Forces 17 181 17 [1,3,0,10,0,14,8,0,15,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137484 : Forces 17 181 17 [1,3,16,10,0,14,8,0,15,9,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x10b66316318a2a4a0e21061e2948),(667,p 0x42d98c59321071a2948)] ?_
  decide +kernel

theorem step161510 : Forces 17 181 18 [1,3,0,10,16,14,8,0,15,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161511 : Forces 17 181 18 [1,3,17,10,16,14,8,0,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161512 : Forces 17 181 18 [1,3,0,10,16,14,8,17,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step161513 : Forces 17 181 18 [1,3,0,10,16,14,8,0,15,9,12,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step161514 : Forces 17 181 18 [1,3,0,10,16,14,8,0,15,9,12,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137485 : Forces 17 181 17 [1,3,0,10,16,14,8,0,15,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161513⟩, step161514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137486 : Forces 17 181 17 [1,3,0,10,0,14,8,16,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step161515 : Forces 17 181 18 [1,3,0,10,0,14,8,0,15,9,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161516 : Forces 17 181 18 [1,3,17,10,0,14,8,0,15,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step173652 : Forces 17 181 19 [1,3,0,10,17,14,8,0,15,9,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173653 : Forces 17 181 19 [1,3,18,10,17,14,8,0,15,9,12,16,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 28 ?_
  decide +kernel

theorem step173654 : Forces 17 181 19 [1,3,0,10,17,14,8,18,15,9,12,16,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step173655 : Forces 17 181 19 [1,3,0,10,17,14,8,0,15,9,12,16,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step161517 : Forces 17 181 18 [1,3,0,10,17,14,8,0,15,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161518 : Forces 17 181 18 [1,3,0,10,0,14,8,17,15,9,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step161519 : Forces 17 181 18 [1,3,0,10,0,14,8,0,15,9,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137487 : Forces 17 181 17 [1,3,0,10,0,14,8,0,15,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161516⟩, True.intro⟩, step161517⟩, True.intro⟩, True.intro⟩, step161518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137488 : Forces 17 181 17 [1,3,0,10,0,14,8,0,15,9,12,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109014 : Forces 17 181 16 [1,3,0,10,0,14,8,0,15,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137484⟩, True.intro⟩, step137485⟩, True.intro⟩, True.intro⟩, step137486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137487⟩, step137488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137489 : Forces 17 181 17 [1,3,0,10,0,14,8,0,0,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step137490 : Forces 17 181 17 [1,3,16,10,0,14,8,0,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step137491 : Forces 17 181 17 [1,3,0,10,16,14,8,0,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step161520 : Forces 17 181 18 [1,3,0,10,0,14,8,16,0,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161521 : Forces 17 181 18 [1,3,17,10,0,14,8,16,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step161522 : Forces 17 181 18 [1,3,0,10,17,14,8,16,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161523 : Forces 17 181 18 [1,3,0,10,0,14,8,16,17,9,12,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step161524 : Forces 17 181 18 [1,3,0,10,0,14,8,16,0,9,12,15,17,6,5,2] [] Required := by
  refine collision 5 8 11 14 38 ?_
  decide +kernel

theorem step137492 : Forces 17 181 17 [1,3,0,10,0,14,8,16,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161521⟩, True.intro⟩, step161522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161525 : Forces 17 181 18 [1,3,0,10,0,14,8,0,16,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161526 : Forces 17 181 18 [1,3,17,10,0,14,8,0,16,9,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step161527 : Forces 17 181 18 [1,3,0,10,17,14,8,0,16,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161528 : Forces 17 181 18 [1,3,0,10,0,14,8,17,16,9,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step161529 : Forces 17 181 18 [1,3,0,10,0,14,8,0,16,9,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step137493 : Forces 17 181 17 [1,3,0,10,0,14,8,0,16,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161526⟩, True.intro⟩, step161527⟩, True.intro⟩, True.intro⟩, step161528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137494 : Forces 17 181 17 [1,3,0,10,0,14,8,0,0,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109015 : Forces 17 181 16 [1,3,0,10,0,14,8,0,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137490⟩, True.intro⟩, step137491⟩, True.intro⟩, True.intro⟩, step137492⟩, step137493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109016 : Forces 17 181 16 [1,3,0,10,0,14,8,0,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88181 : Forces 17 181 15 [1,3,0,10,0,14,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109011⟩, True.intro⟩, step109012⟩, True.intro⟩, True.intro⟩, step109013⟩, step109014⟩, True.intro⟩, True.intro⟩, step109015⟩, step109016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109017 : Forces 17 181 16 [1,3,0,10,0,0,8,14,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step109018 : Forces 17 181 16 [1,3,15,10,0,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step137495 : Forces 17 181 17 [1,3,0,10,15,0,8,14,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137496 : Forces 17 181 17 [1,3,16,10,15,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step161530 : Forces 17 181 18 [1,3,0,10,15,16,8,14,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161531 : Forces 17 181 18 [1,3,17,10,15,16,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161532 : Forces 17 181 18 [1,3,0,10,15,16,8,14,17,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step161533 : Forces 17 181 18 [1,3,0,10,15,16,8,14,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step161534 : Forces 17 181 18 [1,3,0,10,15,16,8,14,0,9,12,0,17,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cc58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step137497 : Forces 17 181 17 [1,3,0,10,15,16,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161532⟩, True.intro⟩, True.intro⟩, step161533⟩, step161534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137498 : Forces 17 181 17 [1,3,0,10,15,0,8,14,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step161535 : Forces 17 181 18 [1,3,0,10,15,0,8,14,0,9,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161536 : Forces 17 181 18 [1,3,17,10,15,0,8,14,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161537 : Forces 17 181 18 [1,3,0,10,15,17,8,14,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step161538 : Forces 17 181 18 [1,3,0,10,15,0,8,14,17,9,12,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831439882c518828c2)] ?_
  decide +kernel

theorem step161539 : Forces 17 181 18 [1,3,0,10,15,0,8,14,0,9,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137499 : Forces 17 181 17 [1,3,0,10,15,0,8,14,0,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161536⟩, True.intro⟩, True.intro⟩, step161537⟩, True.intro⟩, True.intro⟩, step161538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137500 : Forces 17 181 17 [1,3,0,10,15,0,8,14,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109019 : Forces 17 181 16 [1,3,0,10,15,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137496⟩, True.intro⟩, True.intro⟩, step137497⟩, True.intro⟩, True.intro⟩, step137498⟩, True.intro⟩, True.intro⟩, step137499⟩, step137500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137501 : Forces 17 181 17 [1,3,0,10,0,15,8,14,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step137502 : Forces 17 181 17 [1,3,16,10,0,15,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step161540 : Forces 17 181 18 [1,3,0,10,16,15,8,14,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161541 : Forces 17 181 18 [1,3,17,10,16,15,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161542 : Forces 17 181 18 [1,3,0,10,16,15,8,14,17,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step173656 : Forces 17 181 19 [1,3,0,10,16,15,8,14,0,9,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173657 : Forces 17 181 19 [1,3,18,10,16,15,8,14,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173658 : Forces 17 181 19 [1,3,0,10,16,15,8,14,18,9,12,17,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step173659 : Forces 17 181 19 [1,3,0,10,16,15,8,14,0,9,12,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step161543 : Forces 17 181 18 [1,3,0,10,16,15,8,14,0,9,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161544 : Forces 17 181 18 [1,3,0,10,16,15,8,14,0,9,12,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137503 : Forces 17 181 17 [1,3,0,10,16,15,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161542⟩, True.intro⟩, True.intro⟩, step161543⟩, step161544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137504 : Forces 17 181 17 [1,3,0,10,0,15,8,14,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step137505 : Forces 17 181 17 [1,3,0,10,0,15,8,14,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step137506 : Forces 17 181 17 [1,3,0,10,0,15,8,14,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109020 : Forces 17 181 16 [1,3,0,10,0,15,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137502⟩, True.intro⟩, step137503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137504⟩, True.intro⟩, True.intro⟩, step137505⟩, step137506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109021 : Forces 17 181 16 [1,3,0,10,0,0,8,14,15,9,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x861358b18c50c6249a239482c518828c2),(666,p 0x42e98c58c62889e314824418820c2)] ?_
  decide +kernel

theorem step137507 : Forces 17 181 17 [1,3,0,10,0,0,8,14,0,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step137508 : Forces 17 181 17 [1,3,16,10,0,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a25291a294a)] ?_
  decide +kernel

theorem step161545 : Forces 17 181 18 [1,3,0,10,16,0,8,14,0,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161546 : Forces 17 181 18 [1,3,17,10,16,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step173660 : Forces 17 181 19 [1,3,0,10,16,17,8,14,0,9,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173661 : Forces 17 181 19 [1,3,18,10,16,17,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173662 : Forces 17 181 19 [1,3,0,10,16,17,8,14,18,9,12,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step173663 : Forces 17 181 19 [1,3,0,10,16,17,8,14,0,9,12,15,18,6,5,2] [] Required := by
  refine collision 5 8 11 14 39 ?_
  decide +kernel

theorem step161547 : Forces 17 181 18 [1,3,0,10,16,17,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161548 : Forces 17 181 18 [1,3,0,10,16,0,8,14,17,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step161549 : Forces 17 181 18 [1,3,0,10,16,0,8,14,0,9,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step137509 : Forces 17 181 17 [1,3,0,10,16,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161546⟩, True.intro⟩, True.intro⟩, step161547⟩, True.intro⟩, True.intro⟩, step161548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161550 : Forces 17 181 18 [1,3,0,10,0,16,8,14,0,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161551 : Forces 17 181 18 [1,3,17,10,0,16,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step161552 : Forces 17 181 18 [1,3,0,10,17,16,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161553 : Forces 17 181 18 [1,3,0,10,0,16,8,14,17,9,12,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step161554 : Forces 17 181 18 [1,3,0,10,0,16,8,14,0,9,12,15,17,6,5,2] [] Required := by
  refine collision 5 8 11 14 38 ?_
  decide +kernel

theorem step137510 : Forces 17 181 17 [1,3,0,10,0,16,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161551⟩, True.intro⟩, step161552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137511 : Forces 17 181 17 [1,3,0,10,0,0,8,14,16,9,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x2141ac1cd58d6a89a239482c518828c2),(953,p 0x84d6b089e294824418820c2),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step137512 : Forces 17 181 17 [1,3,0,10,0,0,8,14,0,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109022 : Forces 17 181 16 [1,3,0,10,0,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137508⟩, True.intro⟩, step137509⟩, step137510⟩, True.intro⟩, True.intro⟩, step137511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109023 : Forces 17 181 16 [1,3,0,10,0,0,8,14,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88182 : Forces 17 181 15 [1,3,0,10,0,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109018⟩, True.intro⟩, step109019⟩, step109020⟩, True.intro⟩, True.intro⟩, step109021⟩, True.intro⟩, True.intro⟩, step109022⟩, step109023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109024 : Forces 17 181 16 [1,3,0,10,0,0,8,0,14,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step109025 : Forces 17 181 16 [1,3,15,10,0,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step137513 : Forces 17 181 17 [1,3,0,10,15,0,8,0,14,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137514 : Forces 17 181 17 [1,3,16,10,15,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59325071e398a)] ?_
  decide +kernel

theorem step161555 : Forces 17 181 18 [1,3,0,10,15,16,8,0,14,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161556 : Forces 17 181 18 [1,3,17,10,15,16,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161557 : Forces 17 181 18 [1,3,0,10,15,16,8,17,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step173664 : Forces 17 181 19 [1,3,0,10,15,16,8,0,14,9,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173665 : Forces 17 181 19 [1,3,18,10,15,16,8,0,14,9,12,17,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173666 : Forces 17 181 19 [1,3,0,10,15,16,8,18,14,9,12,17,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 41 ?_
  decide +kernel

theorem step173667 : Forces 17 181 19 [1,3,0,10,15,16,8,0,14,9,12,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step161558 : Forces 17 181 18 [1,3,0,10,15,16,8,0,14,9,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161559 : Forces 17 181 18 [1,3,0,10,15,16,8,0,14,9,12,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137515 : Forces 17 181 17 [1,3,0,10,15,16,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161558⟩, step161559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137516 : Forces 17 181 17 [1,3,0,10,15,0,8,16,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step137517 : Forces 17 181 17 [1,3,0,10,15,0,8,0,14,9,12,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step137518 : Forces 17 181 17 [1,3,0,10,15,0,8,0,14,9,12,0,16,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(278,p 0x426b16318a2a520e44731439882c518828c2),(833,p 0x3a6316318a2a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step109026 : Forces 17 181 16 [1,3,0,10,15,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137514⟩, True.intro⟩, True.intro⟩, step137515⟩, True.intro⟩, step137516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137517⟩, step137518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109027 : Forces 17 181 16 [1,3,0,10,0,15,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step109028 : Forces 17 181 16 [1,3,0,10,0,0,8,15,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step137519 : Forces 17 181 17 [1,3,0,10,0,0,8,0,14,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step137520 : Forces 17 181 17 [1,3,16,10,0,0,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x426b584c841c79a2948),(2,p 0x735a4c841c7962948)] ?_
  decide +kernel

theorem step137521 : Forces 17 181 17 [1,3,0,10,16,0,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step161560 : Forces 17 181 18 [1,3,0,10,0,16,8,0,14,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161561 : Forces 17 181 18 [1,3,17,10,0,16,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step161562 : Forces 17 181 18 [1,3,0,10,17,16,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step173668 : Forces 17 181 19 [1,3,0,10,0,16,8,17,14,9,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173669 : Forces 17 181 19 [1,3,18,10,0,16,8,17,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173670 : Forces 17 181 19 [1,3,0,10,18,16,8,17,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 52 ?_
  decide +kernel

theorem step173671 : Forces 17 181 19 [1,3,0,10,0,16,8,17,14,9,12,15,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161563 : Forces 17 181 18 [1,3,0,10,0,16,8,17,14,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173669⟩, True.intro⟩, step173670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161564 : Forces 17 181 18 [1,3,0,10,0,16,8,0,14,9,12,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137522 : Forces 17 181 17 [1,3,0,10,0,16,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161561⟩, True.intro⟩, step161562⟩, True.intro⟩, True.intro⟩, step161563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137523 : Forces 17 181 17 [1,3,0,10,0,0,8,16,14,9,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x2141ac1cd58d6a89a239482c518828c2),(953,p 0x84d6b089e294824418820c2),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step137524 : Forces 17 181 17 [1,3,0,10,0,0,8,0,14,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109029 : Forces 17 181 16 [1,3,0,10,0,0,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137520⟩, True.intro⟩, step137521⟩, step137522⟩, True.intro⟩, step137523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109030 : Forces 17 181 16 [1,3,0,10,0,0,8,0,14,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88183 : Forces 17 181 15 [1,3,0,10,0,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109025⟩, True.intro⟩, step109026⟩, step109027⟩, True.intro⟩, step109028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109029⟩, step109030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109031 : Forces 17 181 16 [1,3,0,10,0,0,8,0,0,9,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step109032 : Forces 17 181 16 [1,3,15,10,0,0,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step137525 : Forces 17 181 17 [1,3,0,10,15,0,8,0,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e549314398834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e548314398834618830c2),(12,p 0x2141ac1cd58d6a8cae520e4c8314398834518828c2),(8,p 0x426b585d5250722398a24418820c2),(4,p 0x6b5a55121071e318a1c318818c2),(2,p 0x6b5a4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step137526 : Forces 17 181 17 [1,3,16,10,15,0,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step137527 : Forces 17 181 17 [1,3,0,10,15,16,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x2141ac1ad59954a41c420c2c518828c2),(1,p 0x4c842018c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step161565 : Forces 17 181 18 [1,3,0,10,15,0,8,16,0,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161566 : Forces 17 181 18 [1,3,17,10,15,0,8,16,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161567 : Forces 17 181 18 [1,3,0,10,15,17,8,16,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step161568 : Forces 17 181 18 [1,3,0,10,15,0,8,16,17,9,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161569 : Forces 17 181 18 [1,3,0,10,15,0,8,16,0,9,12,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step137528 : Forces 17 181 17 [1,3,0,10,15,0,8,16,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161566⟩, True.intro⟩, True.intro⟩, step161567⟩, True.intro⟩, True.intro⟩, step161568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137529 : Forces 17 181 17 [1,3,0,10,15,0,8,0,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step137530 : Forces 17 181 17 [1,3,0,10,15,0,8,0,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e549314398834618830c2),(4,p 0xcae5a0e548314398834618830c2),(12,p 0xcae520e4c8314398834518828c2),(8,p 0x5d5250722398a24418820c2),(4,p 0x55121071e318a1c318818c2),(2,p 0x4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109033 : Forces 17 181 16 [1,3,0,10,15,0,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137526⟩, True.intro⟩, True.intro⟩, step137527⟩, True.intro⟩, step137528⟩, step137529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137531 : Forces 17 181 17 [1,3,0,10,0,15,8,0,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step137532 : Forces 17 181 17 [1,3,16,10,0,15,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step137533 : Forces 17 181 17 [1,3,0,10,16,15,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step161570 : Forces 17 181 18 [1,3,0,10,0,15,8,16,0,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161571 : Forces 17 181 18 [1,3,17,10,0,15,8,16,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step173672 : Forces 17 181 19 [1,3,0,10,17,15,8,16,0,9,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173673 : Forces 17 181 19 [1,3,18,10,17,15,8,16,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173674 : Forces 17 181 19 [1,3,0,10,17,15,8,16,18,9,12,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step173675 : Forces 17 181 19 [1,3,0,10,17,15,8,16,0,9,12,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step161572 : Forces 17 181 18 [1,3,0,10,17,15,8,16,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161573 : Forces 17 181 18 [1,3,0,10,0,15,8,16,17,9,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161574 : Forces 17 181 18 [1,3,0,10,0,15,8,16,0,9,12,14,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137534 : Forces 17 181 17 [1,3,0,10,0,15,8,16,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161571⟩, True.intro⟩, step161572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161575 : Forces 17 181 18 [1,3,0,10,0,15,8,0,16,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161576 : Forces 17 181 18 [1,3,17,10,0,15,8,0,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step173676 : Forces 17 181 19 [1,3,0,10,17,15,8,0,16,9,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173677 : Forces 17 181 19 [1,3,18,10,17,15,8,0,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173678 : Forces 17 181 19 [1,3,0,10,17,15,8,18,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173679 : Forces 17 181 19 [1,3,0,10,17,15,8,0,16,9,12,14,18,6,5,2] [] Required := by
  refine collision 4 6 11 13 32 ?_
  decide +kernel

theorem step161577 : Forces 17 181 18 [1,3,0,10,17,15,8,0,16,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161578 : Forces 17 181 18 [1,3,0,10,0,15,8,17,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step161579 : Forces 17 181 18 [1,3,0,10,0,15,8,0,16,9,12,14,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137535 : Forces 17 181 17 [1,3,0,10,0,15,8,0,16,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161576⟩, True.intro⟩, step161577⟩, True.intro⟩, True.intro⟩, step161578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137536 : Forces 17 181 17 [1,3,0,10,0,15,8,0,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109034 : Forces 17 181 16 [1,3,0,10,0,15,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137532⟩, True.intro⟩, step137533⟩, True.intro⟩, True.intro⟩, step137534⟩, step137535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137537 : Forces 17 181 17 [1,3,0,10,0,0,8,15,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step137538 : Forces 17 181 17 [1,3,16,10,0,0,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step137539 : Forces 17 181 17 [1,3,0,10,16,0,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step161580 : Forces 17 181 18 [1,3,0,10,0,16,8,15,0,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161581 : Forces 17 181 18 [1,3,17,10,0,16,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step173680 : Forces 17 181 19 [1,3,0,10,17,16,8,15,0,9,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173681 : Forces 17 181 19 [1,3,18,10,17,16,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173682 : Forces 17 181 19 [1,3,0,10,17,16,8,15,18,9,12,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step173683 : Forces 17 181 19 [1,3,0,10,17,16,8,15,0,9,12,14,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step161582 : Forces 17 181 18 [1,3,0,10,17,16,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161583 : Forces 17 181 18 [1,3,0,10,0,16,8,15,17,9,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161584 : Forces 17 181 18 [1,3,0,10,0,16,8,15,0,9,12,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137540 : Forces 17 181 17 [1,3,0,10,0,16,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161581⟩, True.intro⟩, step161582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161585 : Forces 17 181 18 [1,3,0,10,0,0,8,15,16,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8aa6394834618830c2),(4,p 0x2141ac20d58d6a8aa2394834618830c2),(12,p 0x2141ac1cd58d6a89a2394834518828c2),(8,p 0x84d6b089e294824418820c2),(4,p 0x35ad1e314a1c318818c2),(2,p 0x35ad1a294a1c318818c2)] ?_
  decide +kernel

theorem step161586 : Forces 17 181 18 [1,3,17,10,0,0,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161587 : Forces 17 181 18 [1,3,0,10,17,0,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644731439882c518828c2)] ?_
  decide +kernel

theorem step161588 : Forces 17 181 18 [1,3,0,10,0,17,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step161589 : Forces 17 181 18 [1,3,0,10,0,0,8,15,16,9,12,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137541 : Forces 17 181 17 [1,3,0,10,0,0,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161586⟩, True.intro⟩, step161587⟩, step161588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137542 : Forces 17 181 17 [1,3,0,10,0,0,8,15,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step109035 : Forces 17 181 16 [1,3,0,10,0,0,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137538⟩, True.intro⟩, step137539⟩, step137540⟩, True.intro⟩, True.intro⟩, step137541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137543 : Forces 17 181 17 [1,3,0,10,0,0,8,0,15,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step137544 : Forces 17 181 17 [1,3,16,10,0,0,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step137545 : Forces 17 181 17 [1,3,0,10,16,0,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137546 : Forces 17 181 17 [1,3,0,10,0,16,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step137547 : Forces 17 181 17 [1,3,0,10,0,0,8,16,15,9,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step137548 : Forces 17 181 17 [1,3,0,10,0,0,8,0,15,9,12,14,16,6,5,2] [] Required := by
  refine collision 8 11 11 14 36 ?_
  decide +kernel

theorem step109036 : Forces 17 181 16 [1,3,0,10,0,0,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137544⟩, True.intro⟩, step137545⟩, step137546⟩, True.intro⟩, step137547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109037 : Forces 17 181 16 [1,3,0,10,0,0,8,0,0,9,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88184 : Forces 17 181 15 [1,3,0,10,0,0,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109032⟩, True.intro⟩, step109033⟩, step109034⟩, True.intro⟩, step109035⟩, step109036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88185 : Forces 17 181 15 [1,3,0,10,0,0,8,0,0,9,12,0,14,6,5,2] [] Required := by
  refine priced 9999 [(1176,p 0x21358b18c51754a41c89e39482c418820c2),(589,p 0x18c61544841c79629481c318818c2),(588,p 0x1321081a294a)] ?_
  decide +kernel

theorem step71401 : Forces 17 181 14 [1,3,0,10,0,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88179⟩, True.intro⟩, step88180⟩, step88181⟩, True.intro⟩, step88182⟩, step88183⟩, True.intro⟩, True.intro⟩, step88184⟩, step88185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52682 : Forces 17 181 13 [1,3,0,10,0,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71401
  decide +kernel

end Pure17L181
