import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88490 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,10,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step88491 : Forces 17 181 15 [1,3,14,12,0,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step109752 : Forces 17 181 16 [1,3,0,12,14,0,8,0,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109753 : Forces 17 181 16 [1,3,15,12,14,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138593 : Forces 17 181 17 [1,3,0,12,14,15,8,0,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step138594 : Forces 17 181 17 [1,3,16,12,14,15,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162480 : Forces 17 181 18 [1,3,0,12,14,15,8,16,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162481 : Forces 17 181 18 [1,3,17,12,14,15,8,16,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step162482 : Forces 17 181 18 [1,3,0,12,14,15,8,16,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step162483 : Forces 17 181 18 [1,3,0,12,14,15,8,16,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162484 : Forces 17 181 18 [1,3,0,12,14,15,8,16,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step138595 : Forces 17 181 17 [1,3,0,12,14,15,8,16,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162482⟩, True.intro⟩, True.intro⟩, step162483⟩, step162484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138596 : Forces 17 181 17 [1,3,0,12,14,15,8,0,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step138597 : Forces 17 181 17 [1,3,0,12,14,15,8,0,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step138598 : Forces 17 181 17 [1,3,0,12,14,15,8,0,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109754 : Forces 17 181 16 [1,3,0,12,14,15,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138595⟩, step138596⟩, True.intro⟩, True.intro⟩, step138597⟩, step138598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138599 : Forces 17 181 17 [1,3,0,12,14,0,8,15,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138600 : Forces 17 181 17 [1,3,16,12,14,0,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162485 : Forces 17 181 18 [1,3,0,12,14,16,8,15,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162486 : Forces 17 181 18 [1,3,17,12,14,16,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step162487 : Forces 17 181 18 [1,3,0,12,14,16,8,15,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step162488 : Forces 17 181 18 [1,3,0,12,14,16,8,15,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162489 : Forces 17 181 18 [1,3,0,12,14,16,8,15,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138601 : Forces 17 181 17 [1,3,0,12,14,16,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162487⟩, True.intro⟩, True.intro⟩, step162488⟩, step162489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138602 : Forces 17 181 17 [1,3,0,12,14,0,8,15,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step162490 : Forces 17 181 18 [1,3,0,12,14,0,8,15,0,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step162491 : Forces 17 181 18 [1,3,17,12,14,0,8,15,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step162492 : Forces 17 181 18 [1,3,0,12,14,17,8,15,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162493 : Forces 17 181 18 [1,3,0,12,14,0,8,15,17,10,9,16,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step162494 : Forces 17 181 18 [1,3,0,12,14,0,8,15,0,10,9,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138603 : Forces 17 181 17 [1,3,0,12,14,0,8,15,0,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162491⟩, True.intro⟩, True.intro⟩, step162492⟩, True.intro⟩, True.intro⟩, step162493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138604 : Forces 17 181 17 [1,3,0,12,14,0,8,15,0,10,9,0,16,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x85062c731464b4a05a4e4c831439882c518828c2),(555,p 0xc98c59525281e318a1c318818c2),(1111,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step109755 : Forces 17 181 16 [1,3,0,12,14,0,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138600⟩, True.intro⟩, True.intro⟩, step138601⟩, True.intro⟩, True.intro⟩, step138602⟩, True.intro⟩, True.intro⟩, step138603⟩, step138604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138605 : Forces 17 181 17 [1,3,0,12,14,0,8,0,15,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138606 : Forces 17 181 17 [1,3,16,12,14,0,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162495 : Forces 17 181 18 [1,3,0,12,14,16,8,0,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162496 : Forces 17 181 18 [1,3,17,12,14,16,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x216cc62c631454941c420c),(667,p 0x85b318b26420e)] ?_
  decide +kernel

theorem step162497 : Forces 17 181 18 [1,3,0,12,14,16,8,17,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step162498 : Forces 17 181 18 [1,3,0,12,14,16,8,0,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162499 : Forces 17 181 18 [1,3,0,12,14,16,8,0,15,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138607 : Forces 17 181 17 [1,3,0,12,14,16,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162498⟩, step162499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162500 : Forces 17 181 18 [1,3,0,12,14,0,8,16,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step162501 : Forces 17 181 18 [1,3,17,12,14,0,8,16,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630318c)] ?_
  decide +kernel

theorem step162502 : Forces 17 181 18 [1,3,0,12,14,17,8,16,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step162503 : Forces 17 181 18 [1,3,0,12,14,0,8,16,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162504 : Forces 17 181 18 [1,3,0,12,14,0,8,16,15,10,9,0,17,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x10a0c58d62863124c831439882c518828c2),(1177,p 0x19318b1e318a24318818c2)] ?_
  decide +kernel

theorem step138608 : Forces 17 181 17 [1,3,0,12,14,0,8,16,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162501⟩, True.intro⟩, True.intro⟩, step162502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162503⟩, step162504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138609 : Forces 17 181 17 [1,3,0,12,14,0,8,0,15,10,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138610 : Forces 17 181 17 [1,3,0,12,14,0,8,0,15,10,9,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84f62c631431892e520e4c831439882c518828c2),(1,p 0xc98c59321071e318a24318818c2)] ?_
  decide +kernel

theorem step109756 : Forces 17 181 16 [1,3,0,12,14,0,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138606⟩, True.intro⟩, True.intro⟩, step138607⟩, True.intro⟩, step138608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138609⟩, step138610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138611 : Forces 17 181 17 [1,3,0,12,14,0,8,0,0,10,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e549314398834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e548314398834618830c2),(12,p 0x2141ac1cd58d6a8cae520e4c8314398834518828c2),(8,p 0x426b585d5250722398a24418820c2),(4,p 0x6b5a55121071e318a1c318818c2),(2,p 0x6b5a4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step138612 : Forces 17 181 17 [1,3,16,12,14,0,8,0,0,10,9,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step138613 : Forces 17 181 17 [1,3,0,12,14,16,8,0,0,10,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step138614 : Forces 17 181 17 [1,3,0,12,14,0,8,16,0,10,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step138615 : Forces 17 181 17 [1,3,0,12,14,0,8,0,16,10,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step138616 : Forces 17 181 17 [1,3,0,12,14,0,8,0,0,10,9,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e549314398834618830c2),(4,p 0xcae5a0e548314398834618830c2),(12,p 0xcae520e4c8314398834518828c2),(8,p 0x5d5250722398a24418820c2),(4,p 0x55121071e318a1c318818c2),(2,p 0x4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109757 : Forces 17 181 16 [1,3,0,12,14,0,8,0,0,10,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138612⟩, True.intro⟩, True.intro⟩, step138613⟩, True.intro⟩, step138614⟩, step138615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109758 : Forces 17 181 16 [1,3,0,12,14,0,8,0,0,10,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step88492 : Forces 17 181 15 [1,3,0,12,14,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109753⟩, True.intro⟩, True.intro⟩, step109754⟩, True.intro⟩, step109755⟩, step109756⟩, True.intro⟩, True.intro⟩, step109757⟩, step109758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109759 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109760 : Forces 17 181 16 [1,3,15,12,0,14,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138617 : Forces 17 181 17 [1,3,0,12,15,14,8,0,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step138618 : Forces 17 181 17 [1,3,16,12,15,14,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step138619 : Forces 17 181 17 [1,3,0,12,15,14,8,16,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step162505 : Forces 17 181 18 [1,3,0,12,15,14,8,0,16,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162506 : Forces 17 181 18 [1,3,17,12,15,14,8,0,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step162507 : Forces 17 181 18 [1,3,0,12,15,14,8,17,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step162508 : Forces 17 181 18 [1,3,0,12,15,14,8,0,16,10,9,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162509 : Forces 17 181 18 [1,3,0,12,15,14,8,0,16,10,9,0,17,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x428316418a1ac4992d0716830941442083c718838c2),(667,p 0x74c62c631454941c420c24418820c2),(333,p 0x19318b22420e1c318818c2)] ?_
  decide +kernel

theorem step138620 : Forces 17 181 17 [1,3,0,12,15,14,8,0,16,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162508⟩, step162509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138621 : Forces 17 181 17 [1,3,0,12,15,14,8,0,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step138622 : Forces 17 181 17 [1,3,0,12,15,14,8,0,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109761 : Forces 17 181 16 [1,3,0,12,15,14,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138619⟩, step138620⟩, True.intro⟩, True.intro⟩, step138621⟩, step138622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138623 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step138624 : Forces 17 181 17 [1,3,16,12,0,14,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step138625 : Forces 17 181 17 [1,3,0,12,16,14,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step138626 : Forces 17 181 17 [1,3,0,12,0,14,8,15,16,10,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(741,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step138627 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(439,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(87,p 0x10a0d6106ac6b5464b4a05a4e25262239482c518828c2),(176,p 0x2135ac2e525025271e294824418820c2),(526,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138628 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109762 : Forces 17 181 16 [1,3,0,12,0,14,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138624⟩, True.intro⟩, step138625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138626⟩, True.intro⟩, True.intro⟩, step138627⟩, step138628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138629 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step138630 : Forces 17 181 17 [1,3,16,12,0,14,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162510 : Forces 17 181 18 [1,3,0,12,16,14,8,0,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162511 : Forces 17 181 18 [1,3,17,12,16,14,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x216cc62c631454941c420c),(667,p 0x85b318b26420e)] ?_
  decide +kernel

theorem step162512 : Forces 17 181 18 [1,3,0,12,16,14,8,17,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step174024 : Forces 17 181 19 [1,3,0,12,16,14,8,0,15,10,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174025 : Forces 17 181 19 [1,3,18,12,16,14,8,0,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step174026 : Forces 17 181 19 [1,3,0,12,16,14,8,18,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step174027 : Forces 17 181 19 [1,3,0,12,16,14,8,0,15,10,9,17,18,6,5,2] [] Required := by
  refine collision 3 7 10 14 50 ?_
  decide +kernel

theorem step162513 : Forces 17 181 18 [1,3,0,12,16,14,8,0,15,10,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162514 : Forces 17 181 18 [1,3,0,12,16,14,8,0,15,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138631 : Forces 17 181 17 [1,3,0,12,16,14,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162513⟩, step162514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138632 : Forces 17 181 17 [1,3,0,12,0,14,8,16,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(741,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step138633 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,10,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138634 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,10,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109763 : Forces 17 181 16 [1,3,0,12,0,14,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138630⟩, True.intro⟩, step138631⟩, True.intro⟩, True.intro⟩, step138632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138633⟩, step138634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109764 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 10000 [(452,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(113,p 0x2141ac20d58e6a8cae520e25062239482c518828c2),(452,p 0x1ad69544841c294a1c318818c2),(282,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109765 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,10,9,0,15,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x10a0c58e628cae5a0e25062239482c518828c2),(667,p 0xe98c58c628baa4a0e21061e314824418820c2),(1000,p 0x32631655121071a29481c318818c2),(333,p 0x94a4294a)] ?_
  decide +kernel

theorem step88493 : Forces 17 181 15 [1,3,0,12,0,14,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109760⟩, True.intro⟩, step109761⟩, True.intro⟩, True.intro⟩, step109762⟩, step109763⟩, True.intro⟩, True.intro⟩, step109764⟩, step109765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109766 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step109767 : Forces 17 181 16 [1,3,15,12,0,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138635 : Forces 17 181 17 [1,3,0,12,15,0,8,14,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138636 : Forces 17 181 17 [1,3,16,12,15,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162515 : Forces 17 181 18 [1,3,0,12,15,16,8,14,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162516 : Forces 17 181 18 [1,3,17,12,15,16,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step162517 : Forces 17 181 18 [1,3,0,12,15,16,8,14,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step174028 : Forces 17 181 19 [1,3,0,12,15,16,8,14,0,10,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174029 : Forces 17 181 19 [1,3,18,12,15,16,8,14,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step174030 : Forces 17 181 19 [1,3,0,12,15,16,8,14,18,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 51 ?_
  decide +kernel

theorem step174031 : Forces 17 181 19 [1,3,0,12,15,16,8,14,0,10,9,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step162518 : Forces 17 181 18 [1,3,0,12,15,16,8,14,0,10,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162519 : Forces 17 181 18 [1,3,0,12,15,16,8,14,0,10,9,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step138637 : Forces 17 181 17 [1,3,0,12,15,16,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162517⟩, True.intro⟩, True.intro⟩, step162518⟩, step162519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162520 : Forces 17 181 18 [1,3,0,12,15,0,8,14,16,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step162521 : Forces 17 181 18 [1,3,17,12,15,0,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 48 ?_
  decide +kernel

theorem step162522 : Forces 17 181 18 [1,3,0,12,15,17,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 40 ?_
  decide +kernel

theorem step162523 : Forces 17 181 18 [1,3,0,12,15,0,8,14,16,10,9,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162524 : Forces 17 181 18 [1,3,0,12,15,0,8,14,16,10,9,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138638 : Forces 17 181 17 [1,3,0,12,15,0,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162521⟩, True.intro⟩, True.intro⟩, step162522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162523⟩, step162524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162525 : Forces 17 181 18 [1,3,0,12,15,0,8,14,0,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step162526 : Forces 17 181 18 [1,3,17,12,15,0,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step162527 : Forces 17 181 18 [1,3,0,12,15,17,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162528 : Forces 17 181 18 [1,3,0,12,15,0,8,14,17,10,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step162529 : Forces 17 181 18 [1,3,0,12,15,0,8,14,0,10,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step138639 : Forces 17 181 17 [1,3,0,12,15,0,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162526⟩, True.intro⟩, True.intro⟩, step162527⟩, True.intro⟩, True.intro⟩, step162528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138640 : Forces 17 181 17 [1,3,0,12,15,0,8,14,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109768 : Forces 17 181 16 [1,3,0,12,15,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138636⟩, True.intro⟩, True.intro⟩, step138637⟩, True.intro⟩, True.intro⟩, step138638⟩, True.intro⟩, True.intro⟩, step138639⟩, step138640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138641 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step138642 : Forces 17 181 17 [1,3,16,12,0,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162530 : Forces 17 181 18 [1,3,0,12,16,15,8,14,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162531 : Forces 17 181 18 [1,3,17,12,16,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step162532 : Forces 17 181 18 [1,3,0,12,16,15,8,14,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step174032 : Forces 17 181 19 [1,3,0,12,16,15,8,14,0,10,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174033 : Forces 17 181 19 [1,3,18,12,16,15,8,14,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step174034 : Forces 17 181 19 [1,3,0,12,16,15,8,14,18,10,9,17,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step174035 : Forces 17 181 19 [1,3,0,12,16,15,8,14,0,10,9,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step162533 : Forces 17 181 18 [1,3,0,12,16,15,8,14,0,10,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162534 : Forces 17 181 18 [1,3,0,12,16,15,8,14,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step138643 : Forces 17 181 17 [1,3,0,12,16,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162532⟩, True.intro⟩, True.intro⟩, step162533⟩, step162534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138644 : Forces 17 181 17 [1,3,0,12,0,15,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(741,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step162535 : Forces 17 181 18 [1,3,0,12,0,15,8,14,0,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162536 : Forces 17 181 18 [1,3,17,12,0,15,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step162537 : Forces 17 181 18 [1,3,0,12,17,15,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x42835841ab20d51b312818938b4984a4a3c718838c2),(555,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174036 : Forces 17 181 19 [1,3,0,12,0,15,8,14,17,10,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174037 : Forces 17 181 19 [1,3,18,12,0,15,8,14,17,10,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step174038 : Forces 17 181 19 [1,3,0,12,18,15,8,14,17,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 41 ?_
  decide +kernel

theorem step174039 : Forces 17 181 19 [1,3,0,12,0,15,8,14,17,10,9,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step162538 : Forces 17 181 18 [1,3,0,12,0,15,8,14,17,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174037⟩, True.intro⟩, step174038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162539 : Forces 17 181 18 [1,3,0,12,0,15,8,14,0,10,9,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step138645 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162536⟩, True.intro⟩, step162537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138646 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109769 : Forces 17 181 16 [1,3,0,12,0,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138642⟩, True.intro⟩, step138643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138644⟩, True.intro⟩, True.intro⟩, step138645⟩, step138646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109770 : Forces 17 181 16 [1,3,0,12,0,0,8,14,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step109771 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8c96940b49c9a239482c518828c2),(715,p 0x6b5a25291e294a1c318818c2),(1428,p 0x4a5234529418c6),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step109772 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,10,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(625,p 0xd98c58c628b94940949c89e294824418820c2),(833,p 0xc98c58a4a479629481c318818c2),(1458,p 0x1a294a)] ?_
  decide +kernel

theorem step88494 : Forces 17 181 15 [1,3,0,12,0,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109767⟩, True.intro⟩, step109768⟩, step109769⟩, True.intro⟩, True.intro⟩, step109770⟩, True.intro⟩, True.intro⟩, step109771⟩, step109772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109773 : Forces 17 181 16 [1,3,0,12,0,0,8,0,14,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step109774 : Forces 17 181 16 [1,3,15,12,0,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138647 : Forces 17 181 17 [1,3,0,12,15,0,8,0,14,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138648 : Forces 17 181 17 [1,3,16,12,15,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step138649 : Forces 17 181 17 [1,3,0,12,15,16,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step138650 : Forces 17 181 17 [1,3,0,12,15,0,8,16,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step162540 : Forces 17 181 18 [1,3,0,12,15,0,8,0,14,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162541 : Forces 17 181 18 [1,3,17,12,15,0,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step162542 : Forces 17 181 18 [1,3,0,12,15,17,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162543 : Forces 17 181 18 [1,3,0,12,15,0,8,17,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162544 : Forces 17 181 18 [1,3,0,12,15,0,8,0,14,10,9,16,17,6,5,2] [] Required := by
  refine collision 8 11 11 13 33 ?_
  decide +kernel

theorem step138651 : Forces 17 181 17 [1,3,0,12,15,0,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162541⟩, True.intro⟩, True.intro⟩, step162542⟩, True.intro⟩, step162543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138652 : Forces 17 181 17 [1,3,0,12,15,0,8,0,14,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109775 : Forces 17 181 16 [1,3,0,12,15,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138648⟩, True.intro⟩, True.intro⟩, step138649⟩, True.intro⟩, step138650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138651⟩, step138652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138653 : Forces 17 181 17 [1,3,0,12,0,15,8,0,14,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step138654 : Forces 17 181 17 [1,3,16,12,0,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162545 : Forces 17 181 18 [1,3,0,12,16,15,8,0,14,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162546 : Forces 17 181 18 [1,3,17,12,16,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step162547 : Forces 17 181 18 [1,3,0,12,16,15,8,17,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step174040 : Forces 17 181 19 [1,3,0,12,16,15,8,0,14,10,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174041 : Forces 17 181 19 [1,3,18,12,16,15,8,0,14,10,9,17,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 50 ?_
  decide +kernel

theorem step174042 : Forces 17 181 19 [1,3,0,12,16,15,8,18,14,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step174043 : Forces 17 181 19 [1,3,0,12,16,15,8,0,14,10,9,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step162548 : Forces 17 181 18 [1,3,0,12,16,15,8,0,14,10,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162549 : Forces 17 181 18 [1,3,0,12,16,15,8,0,14,10,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step138655 : Forces 17 181 17 [1,3,0,12,16,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162548⟩, step162549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138656 : Forces 17 181 17 [1,3,0,12,0,15,8,16,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step162550 : Forces 17 181 18 [1,3,0,12,0,15,8,0,14,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162551 : Forces 17 181 18 [1,3,17,12,0,15,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step174044 : Forces 17 181 19 [1,3,0,12,17,15,8,0,14,10,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174045 : Forces 17 181 19 [1,3,18,12,17,15,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step174046 : Forces 17 181 19 [1,3,0,12,17,15,8,18,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 32 ?_
  decide +kernel

theorem step174047 : Forces 17 181 19 [1,3,0,12,17,15,8,0,14,10,9,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step162552 : Forces 17 181 18 [1,3,0,12,17,15,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162553 : Forces 17 181 18 [1,3,0,12,0,15,8,17,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162554 : Forces 17 181 18 [1,3,0,12,0,15,8,0,14,10,9,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step138657 : Forces 17 181 17 [1,3,0,12,0,15,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162551⟩, True.intro⟩, step162552⟩, True.intro⟩, True.intro⟩, step162553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138658 : Forces 17 181 17 [1,3,0,12,0,15,8,0,14,10,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(455,p 0x85062c731431892e5a0e25062239482c518828c2),(681,p 0x366316318a2a4a0e21061e294824418820c2),(303,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step109776 : Forces 17 181 16 [1,3,0,12,0,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138654⟩, True.intro⟩, step138655⟩, True.intro⟩, True.intro⟩, step138656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138657⟩, step138658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109777 : Forces 17 181 16 [1,3,0,12,0,0,8,15,14,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step109778 : Forces 17 181 16 [1,3,0,12,0,0,8,0,14,10,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109779 : Forces 17 181 16 [1,3,0,12,0,0,8,0,14,10,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0c58d62863125cb41c9a239482c518828c2),(800,p 0x74c62c631454941c89e314824418820c2),(267,p 0x3663164c841c79a294824418820c2),(800,p 0x1a294a)] ?_
  decide +kernel

theorem step88495 : Forces 17 181 15 [1,3,0,12,0,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109774⟩, True.intro⟩, step109775⟩, step109776⟩, True.intro⟩, step109777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109778⟩, step109779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88496 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,10,9,14,0,6,5,2] [] Required := by
  refine priced 9998 [(110,p 0x42835841ab20d51b64c41cba641483c718838c2),(549,p 0x42835841ab1cd5195cb41c9a2394834518828c2),(110,p 0x6b5a55121071e294a1c318818c2),(330,p 0x1ad69321081e294a1c318818c2),(1538,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step88497 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,10,9,0,14,6,5,2] [] Required := by
  refine priced 10006 [(455,p 0x21418b1cc5195cb41c9a239482c518828c2),(454,p 0xc98c5974c841c79a294824318818c2),(227,p 0xc98c5974c841c79a29481c318818c2),(1137,p 0xc98c59544841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71440 : Forces 17 181 14 [1,3,0,12,0,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88491⟩, True.intro⟩, step88492⟩, step88493⟩, True.intro⟩, step88494⟩, step88495⟩, True.intro⟩, True.intro⟩, step88496⟩, step88497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52786 : Forces 17 181 13 [1,3,0,12,0,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71440
  decide +kernel

end Pure17L181
