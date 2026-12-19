import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27169 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step27170 : Forces 17 181 12 [1,3,11,0,0,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step49659 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step49660 : Forces 17 181 13 [1,3,12,11,0,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step49661 : Forces 17 181 13 [1,3,0,11,12,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 119 [(3,p 0x430a0c590628db2620e5c931441883c718838c2),(2,p 0x430a0c58d628cae5a0e4c8314398834518828c2),(4,p 0x42e9ac58c628bae520e44731439882c518828c2),(2,p 0x42e9ac58c628bae4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step49662 : Forces 17 181 13 [1,3,0,11,0,12,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x430a0c590628db2620e2d062641483c718838c2),(417,p 0x42d98c58c628baa4a0e21061e314824418820c2),(139,p 0x42d98c58c628ba6420e21061e314824418820c2),(93,p 0x42d98c58c628ba6420e21061a294824418820c2),(92,p 0x216cc62c631455321071a294824418820c2)] ?_
  decide +kernel

theorem step85191 : Forces 17 181 15 [1,3,0,11,0,0,9,12,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step85192 : Forces 17 181 15 [1,3,14,11,0,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step158482 : Forces 17 181 18 [1,3,0,11,14,0,9,12,0,10,6,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step158483 : Forces 17 181 18 [1,3,17,11,14,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step158484 : Forces 17 181 18 [1,3,0,11,14,17,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step158485 : Forces 17 181 18 [1,3,0,11,14,0,9,12,17,10,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x4309cc58d62863124c831439882c518828c2),(555,p 0x42e9ac58c628631244831439882c518828c2)] ?_
  decide +kernel

theorem step158486 : Forces 17 181 18 [1,3,0,11,14,0,9,12,0,10,6,17,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ac83546cc4a0624e5c931441883c718838c2),(334,p 0x10a0d60e6ac6b5464b4a05a4e4c831439882c518828c2),(666,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step158487 : Forces 17 181 18 [1,3,0,11,14,0,9,12,0,10,6,0,17,8,5,2] [] Required := by
  refine collision 3 5 12 14 25 ?_
  decide +kernel

theorem step133334 : Forces 17 181 17 [1,3,0,11,14,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step158482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158483⟩, True.intro⟩, True.intro⟩, step158484⟩, True.intro⟩, True.intro⟩, step158485⟩, True.intro⟩, True.intro⟩, step158486⟩, step158487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105401 : Forces 17 181 16 [1,3,0,11,14,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step133334
  decide +kernel

theorem step85193 : Forces 17 181 15 [1,3,0,11,14,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105401
  decide +kernel

theorem step85194 : Forces 17 181 15 [1,3,0,11,0,14,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 100 [(5,p 0x2185062c731464c4a05a4e292622414834618830c2),(5,p 0x10b66316318a2e525025271e314824418820c2),(1,p 0x859318b18c51725281a294824418820c2),(1,p 0xdb26316252916294824318818c2)] ?_
  decide +kernel

theorem step85195 : Forces 17 181 15 [1,3,0,11,0,0,9,12,14,10,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(122,p 0x2185062c7314318918c40c61cba6414834618830c2),(82,p 0x10c27b16358a18c48c6209a2394834518828c2),(163,p 0x10c27b16358a18c48c6209a239482c518828c2),(82,p 0x861398b1ac50c6249a239482c518828c2),(286,p 0x85d358b18c50c6249a239482c518828c2),(489,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step85196 : Forces 17 181 15 [1,3,0,11,0,0,9,12,0,10,6,14,0,8,5,2] [] Required := by
  refine priced 9999 [(312,p 0x2141ac20d5906a8c98940c49cba641483c718838c2),(313,p 0x2141ac20d58e6a8c98940b49c9a239482c518828c2),(625,p 0x6b5a25291a294a1c318818c2),(625,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step85197 : Forces 17 181 15 [1,3,0,11,0,0,9,12,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0c58d628b96940b49c9a2394834518828c2),(1,p 0xd98c58c628b94940949c89e294824418820c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step69005 : Forces 17 181 14 [1,3,0,11,0,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85192⟩, True.intro⟩, step85193⟩, step85194⟩, True.intro⟩, True.intro⟩, step85195⟩, True.intro⟩, True.intro⟩, step85196⟩, step85197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49663 : Forces 17 181 13 [1,3,0,11,0,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69005
  decide +kernel

theorem step49664 : Forces 17 181 13 [1,3,0,11,0,0,9,0,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 10005 [(255,p 0x430a0c590628731264c41cba641483c718838c2),(162,p 0x4309cc58d62863125cb41c9a239482c518828c2),(185,p 0x42e9ac58c62863125ca41c89e39482c518828c2),(278,p 0x216cc62c631454941c89e314824418820c2),(23,p 0x216cc62c631454941c79e314824418820c2),(208,p 0x2164c62c63144c841c79a294824418820c2)] ?_
  decide +kernel

theorem step49665 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 10003 [(333,p 0x42835841ab20d51b64c41cba2414834618830c2),(334,p 0x42835841ab1ad5195cb41caa2394834618830c2),(666,p 0x1321081a294a1c318818c2)] ?_
  decide +kernel

theorem step49666 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,10,6,0,12,8,5,2] [] Required := by
  refine priced 10001 [(256,p 0x21418b1cc5195cb41caa2414834618830c2),(129,p 0x21418b1cc5195cb41caa2414834518828c2),(256,p 0x21418b1cc5195cb41c9a2394834518828c2),(513,p 0xc98c5974c841c79a294824418820c2),(513,p 0x1321081a294a)] ?_
  decide +kernel

theorem step27171 : Forces 17 181 12 [1,3,0,11,0,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49660⟩, True.intro⟩, step49661⟩, step49662⟩, True.intro⟩, step49663⟩, step49664⟩, True.intro⟩, True.intro⟩, step49665⟩, step49666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49667 : Forces 17 181 13 [1,3,0,0,11,0,9,0,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step49668 : Forces 17 181 13 [1,3,12,0,11,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step85198 : Forces 17 181 15 [1,3,0,12,11,0,9,0,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step85199 : Forces 17 181 15 [1,3,14,12,11,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(136,p 0x2185062c6b146592d072a498a1cc40c61863083182),(137,p 0x2185062c6b146572d072a418a1cc40c61863083182),(409,p 0x861398b1ac5195ca41c99062873103186),(273,p 0x216cc62c63145d5250722398a),(136,p 0xdb2631655121071e318a),(454,p 0x3663184c8420318c)] ?_
  decide +kernel

theorem step85200 : Forces 17 181 15 [1,3,0,12,11,14,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step85201 : Forces 17 181 15 [1,3,0,12,11,0,9,14,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step85202 : Forces 17 181 15 [1,3,0,12,11,0,9,0,14,10,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(194,p 0x2185062c83143589325a0e5c931441883c718838c2),(389,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(291,p 0x2174d62c631431892e520e44731439882c518828c2),(97,p 0x42c98c59321071e398a24418820c2)] ?_
  decide +kernel

theorem step85203 : Forces 17 181 15 [1,3,0,12,11,0,9,0,0,10,6,14,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8cb25a0e4c8314398834618830c2),(1429,p 0x990840631818c6)] ?_
  decide +kernel

theorem step85204 : Forces 17 181 15 [1,3,0,12,11,0,9,0,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 9996 [(508,p 0x10a0c58d628cae5a0e4c831439882c518828c2),(339,p 0x3263165d321071e318a24318818c2),(1356,p 0x32631655121071e318a1c318818c2),(339,p 0x4c8420318c)] ?_
  decide +kernel

theorem step69006 : Forces 17 181 14 [1,3,0,12,11,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85199⟩, True.intro⟩, True.intro⟩, step85200⟩, True.intro⟩, step85201⟩, step85202⟩, True.intro⟩, True.intro⟩, step85203⟩, step85204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49669 : Forces 17 181 13 [1,3,0,12,11,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69006
  decide +kernel

theorem step49670 : Forces 17 181 13 [1,3,0,0,11,12,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(172,p 0x430a0c590628db2620e2d0616829344718838c2),(345,p 0x430a0c590628dae5a0e2d061482913c718838c2),(173,p 0x859318b2e890838b1c318818c2),(517,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step85205 : Forces 17 181 15 [1,3,0,0,11,0,9,12,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step85206 : Forces 17 181 15 [1,3,14,0,11,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step158488 : Forces 17 181 18 [1,3,0,14,11,0,9,12,0,10,6,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step158489 : Forces 17 181 18 [1,3,17,14,11,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step158490 : Forces 17 181 18 [1,3,0,14,11,17,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 5001 [(238,p 0x861418b20c519312816938b4984a4a3c718838c2),(159,p 0x2174d62c63145cb4a0524e2c518828c2)] ?_
  decide +kernel

theorem step158491 : Forces 17 181 18 [1,3,0,14,11,0,9,12,17,10,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x4309cc58d62863124c831439882c518828c2),(555,p 0x42e9ac58c628631244831439882c518828c2)] ?_
  decide +kernel

theorem step158492 : Forces 17 181 18 [1,3,0,14,11,0,9,12,0,10,6,17,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ac83546cc4a0624e5c931441883c718838c2),(334,p 0x10a0d60e6ac6b5464b4a05a4e4c831439882c518828c2),(666,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step158493 : Forces 17 181 18 [1,3,0,14,11,0,9,12,0,10,6,0,17,8,5,2] [] Required := by
  refine collision 3 5 12 14 25 ?_
  decide +kernel

theorem step133335 : Forces 17 181 17 [1,3,0,14,11,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step158488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158489⟩, True.intro⟩, True.intro⟩, step158490⟩, True.intro⟩, True.intro⟩, step158491⟩, True.intro⟩, True.intro⟩, step158492⟩, step158493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105402 : Forces 17 181 16 [1,3,0,14,11,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step133335
  decide +kernel

theorem step85207 : Forces 17 181 15 [1,3,0,14,11,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105402
  decide +kernel

theorem step85208 : Forces 17 181 15 [1,3,0,0,11,14,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(127,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(151,p 0x2185062c7b1464c4a05a4e2d261492913c718838c2),(26,p 0x2185062c7b1464c4a05a4e2d261492913c618830c2),(101,p 0x2185062c731464c4a05a4e2d261492913c618830c2),(177,p 0x2185062c731464b4a05a4e292612929134618830c2),(203,p 0x2164c62ca92940b1c318818c2),(481,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step85209 : Forces 17 181 15 [1,3,0,0,11,0,9,12,14,10,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(500,p 0x8613d8b1ac50c624990628f2c518828c2),(333,p 0x85d358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85210 : Forces 17 181 15 [1,3,0,0,11,0,9,12,0,10,6,14,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac20d5906a8d98940c49ca92629134618830c2),(1,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(3,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step85211 : Forces 17 181 15 [1,3,0,0,11,0,9,12,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0c58d628c96940b49ca90628f34618830c2),(208,p 0x10a0c58d628c96940b49c990628f2c518828c2),(833,p 0x3263165494a078c628b1c318818c2),(209,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step69007 : Forces 17 181 14 [1,3,0,0,11,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85206⟩, step85207⟩, True.intro⟩, step85208⟩, True.intro⟩, True.intro⟩, step85209⟩, True.intro⟩, True.intro⟩, step85210⟩, step85211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49671 : Forces 17 181 13 [1,3,0,0,11,0,9,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69007
  decide +kernel

theorem step49672 : Forces 17 181 13 [1,3,0,0,11,0,9,0,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 9997 [(211,p 0x430a0c590628731264c41cb9462913c718838c2),(71,p 0x4309ec58d62863125cb41c990628f2c518828c2),(281,p 0x4309cc58d62863125cb41c990628f2c518828c2),(282,p 0x2164c62c63144c841c78e628b24418820c2),(70,p 0x10b263164c841c78c628b24318818c2),(423,p 0xeb263164c841c78c628b24318818c2)] ?_
  decide +kernel

theorem step49673 : Forces 17 181 13 [1,3,0,0,11,0,9,0,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x42835841ab20d51d64c41cb9262913c718838c2),(1,p 0x42835841ab1cd51964b41c990628f34618830c2),(1,p 0x1ad69521080c630b1c318818c2),(1,p 0x1321080c63091c318818c2)] ?_
  decide +kernel

theorem step49674 : Forces 17 181 13 [1,3,0,0,11,0,9,0,0,10,6,0,12,8,5,2] [] Required := by
  refine priced 10003 [(131,p 0x21418b20c51b64b41cb9262913c718838c2),(65,p 0x21418b1cc5195cb41c990628f34618830c2),(523,p 0x21398b1ac5175ca41c890628f2c518828c2),(654,p 0xc98c5974c841c78c628b1c318818c2),(196,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step27172 : Forces 17 181 12 [1,3,0,0,11,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49668⟩, step49669⟩, True.intro⟩, step49670⟩, True.intro⟩, step49671⟩, step49672⟩, True.intro⟩, True.intro⟩, step49673⟩, step49674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27173 : Forces 17 181 12 [1,3,0,0,0,11,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(417,p 0x861418b20c51b64c41c5a0c4d13c718838c2),(416,p 0x85b318b18c51754941c420c3cd24418820c2),(417,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step49675 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step49676 : Forces 17 181 13 [1,3,12,0,0,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step85212 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step85213 : Forces 17 181 15 [1,3,14,12,0,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x631825291a294a)] ?_
  decide +kernel

theorem step158494 : Forces 17 181 18 [1,3,0,12,14,0,9,11,0,10,6,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step158495 : Forces 17 181 18 [1,3,17,12,14,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step158496 : Forces 17 181 18 [1,3,0,12,14,17,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step158497 : Forces 17 181 18 [1,3,0,12,14,0,9,11,17,10,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x4309cc58d62863124c831439882c518828c2),(555,p 0x42e9ac58c628631244831439882c518828c2)] ?_
  decide +kernel

theorem step158498 : Forces 17 181 18 [1,3,0,12,14,0,9,11,0,10,6,17,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ac83546cc4a0624e5c931441883c718838c2),(334,p 0x10a0d60e6ac6b5464b4a05a4e4c831439882c518828c2),(666,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step158499 : Forces 17 181 18 [1,3,0,12,14,0,9,11,0,10,6,0,17,8,5,2] [] Required := by
  refine priced 5001 [(147,p 0x85062c731464b4a05a4e4c8314418834518828c2),(147,p 0x84e62c6b145cb4a0524e44831439882c518828c2),(368,p 0x366316318a2e5250252722398a24418820c2)] ?_
  decide +kernel

theorem step133336 : Forces 17 181 17 [1,3,0,12,14,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step158494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158495⟩, True.intro⟩, True.intro⟩, step158496⟩, True.intro⟩, True.intro⟩, step158497⟩, True.intro⟩, True.intro⟩, step158498⟩, step158499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105403 : Forces 17 181 16 [1,3,0,12,14,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step133336
  decide +kernel

theorem step85214 : Forces 17 181 15 [1,3,0,12,14,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105403
  decide +kernel

theorem step85215 : Forces 17 181 15 [1,3,0,12,0,14,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 100 [(5,p 0x2185062c731464c4a05a4e292622414834618830c2),(5,p 0x10b66316318a2e525025271e314824418820c2),(1,p 0x859318b18c51725281a294824418820c2),(1,p 0xdb26316252916294824318818c2)] ?_
  decide +kernel

theorem step85216 : Forces 17 181 15 [1,3,0,12,0,0,9,11,14,10,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(122,p 0x2185062c7314318918c40c61cba6414834618830c2),(82,p 0x10c27b16358a18c48c6209a2394834518828c2),(163,p 0x10c27b16358a18c48c6209a239482c518828c2),(82,p 0x861398b1ac50c6249a239482c518828c2),(286,p 0x85d358b18c50c6249a239482c518828c2),(489,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step85217 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,10,6,14,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step85218 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0c58d628b96940b49c9a2394834518828c2),(1,p 0xd98c58c628b94940949c89e294824418820c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step69008 : Forces 17 181 14 [1,3,0,12,0,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85213⟩, True.intro⟩, step85214⟩, step85215⟩, True.intro⟩, True.intro⟩, step85216⟩, True.intro⟩, True.intro⟩, step85217⟩, step85218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49677 : Forces 17 181 13 [1,3,0,12,0,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69008
  decide +kernel

theorem step85219 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step85220 : Forces 17 181 15 [1,3,14,0,12,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1294863182108)] ?_
  decide +kernel

theorem step158500 : Forces 17 181 18 [1,3,0,14,12,0,9,11,0,10,6,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step158501 : Forces 17 181 18 [1,3,17,14,12,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step158502 : Forces 17 181 18 [1,3,0,14,12,17,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step158503 : Forces 17 181 18 [1,3,0,14,12,0,9,11,17,10,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x4309cc58d62863124c831439882c518828c2),(555,p 0x42e9ac58c628631244831439882c518828c2)] ?_
  decide +kernel

theorem step158504 : Forces 17 181 18 [1,3,0,14,12,0,9,11,0,10,6,17,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ac83546cc4a0624e5c931441883c718838c2),(334,p 0x10a0d60e6ac6b5464b4a05a4e4c831439882c518828c2),(666,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step158505 : Forces 17 181 18 [1,3,0,14,12,0,9,11,0,10,6,0,17,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x84e62c6b145cb4a05a4e4c831439882c518828c2),(477,p 0x18c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step133337 : Forces 17 181 17 [1,3,0,14,12,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step158500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158501⟩, True.intro⟩, True.intro⟩, step158502⟩, True.intro⟩, True.intro⟩, step158503⟩, True.intro⟩, True.intro⟩, step158504⟩, step158505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105404 : Forces 17 181 16 [1,3,0,14,12,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step133337
  decide +kernel

theorem step85221 : Forces 17 181 15 [1,3,0,14,12,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105404
  decide +kernel

theorem step85222 : Forces 17 181 15 [1,3,0,0,12,14,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(127,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(151,p 0x2185062c7b1464c4a05a4e2d261492913c718838c2),(26,p 0x2185062c7b1464c4a05a4e2d261492913c618830c2),(101,p 0x2185062c731464c4a05a4e2d261492913c618830c2),(177,p 0x2185062c731464b4a05a4e292612929134618830c2),(203,p 0x2164c62ca92940b1c318818c2),(481,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step85223 : Forces 17 181 15 [1,3,0,0,12,0,9,11,14,10,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(500,p 0x8613d8b1ac50c624990628f2c518828c2),(333,p 0x85d358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85224 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,10,6,14,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step85225 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0c58d628c96940b49ca90628f34618830c2),(208,p 0x10a0c58d628c96940b49c990628f2c518828c2),(833,p 0x3263165494a078c628b1c318818c2),(209,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step69009 : Forces 17 181 14 [1,3,0,0,12,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85220⟩, step85221⟩, True.intro⟩, step85222⟩, True.intro⟩, True.intro⟩, step85223⟩, True.intro⟩, True.intro⟩, step85224⟩, step85225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49678 : Forces 17 181 13 [1,3,0,0,12,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69009
  decide +kernel

theorem step49679 : Forces 17 181 13 [1,3,0,0,0,12,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(167,p 0x430a0c590628c98940b49c5a4c4d13c718838c2),(166,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(167,p 0x430a0c58e628c98940b49c5a4c4d134618830c2),(333,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(167,p 0x74c6304a523491c318818c2),(333,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step49680 : Forces 17 181 13 [1,3,0,0,0,0,9,11,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c4154cf34618830c2),(4,p 0x10c28316358a18c49544f34618830c2),(12,p 0x10c27316358a18c49344f34518828c2),(8,p 0x85b318b18c5113cb24418820c2),(4,p 0x36c98c58f3491c318818c2),(2,p 0xd98c60d2c91c318818c2)] ?_
  decide +kernel

theorem step49681 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(55,p 0x42835841ab20d51b31281893954cf34618830c2),(328,p 0x42835841ab1ad51931281693954cf34618830c2),(54,p 0x42835841ab1ad519312816939544f34618830c2),(219,p 0x42835841ab1ad5192d2816939544f34618830c2),(54,p 0x42835841ab1ad5192d2816939544f2c518828c2),(547,p 0x35ad12948d2c91c318818c2),(382,p 0x2108)] ?_
  decide +kernel

theorem step49682 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step27174 : Forces 17 181 12 [1,3,0,0,0,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49676⟩, step49677⟩, step49678⟩, step49679⟩, True.intro⟩, True.intro⟩, step49680⟩, True.intro⟩, True.intro⟩, step49681⟩, step49682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27175 : Forces 17 181 12 [1,3,0,0,0,0,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine priced 9997 [(320,p 0x861418b20c50e624c9883975513c718838c2),(46,p 0x861418b1ac50c624b96839344f34518828c2),(92,p 0x85d358b18c50c624b9483913cd2c518828c2),(412,p 0x42d98c58c628a92838f3cb24418820c2),(228,p 0x42c98c58c628992838f3cb24418820c2),(23,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step27176 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 9997 [(526,p 0x8506b0835641aa36c9883974d13c618830c2),(1053,p 0xd6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step27177 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 9999 [(351,p 0x428316398a32b96839344f2c518828c2),(175,p 0x427316358a2eb96839344f2c518828c2),(527,p 0x366316318a2e99083913cb24418820c2),(175,p 0x19318b2e990838f34b1c318818c2),(351,p 0x19318b2a890838f34b1c318818c2),(175,p 0x318c2a890838f34b1c318818c2),(527,p 0x4c84206962108)] ?_
  decide +kernel

theorem step10930 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step27169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27170⟩, step27171⟩, step27172⟩, step27173⟩, True.intro⟩, step27174⟩, step27175⟩, True.intro⟩, True.intro⟩, step27176⟩, step27177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10931 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,6,10,0,8,5,2] [] Required := by
  refine priced 10006 [(93,p 0x10a0d6106ad0b6c9883974d13c718838c2),(277,p 0x10a0d6106acdb2c96839344f34618830c2),(371,p 0x10a0d6106acdb2c96839344f34518828c2),(463,p 0x2a990840f2c91c318818c2),(185,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step10932 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 10003 [(83,p 0x85062d0b6b9683954d134618830c2),(248,p 0x85062cdb2b96839544f34618830c2),(165,p 0x85062cdb2b96839344f2c518828c2),(330,p 0x74d62ccaea9283913cd2c418820c2),(166,p 0x74d62cbae99283913cb24418820c2),(413,p 0xc630baa990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10933 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb262505d54cf34618830c2),(4,p 0x2185062cdb25a505d544f34618830c2),(12,p 0x2184e62cdb25a5055344f34518828c2),(8,p 0x216cc62ccae52504d13cb24418820c2),(4,p 0x6d9318b2e525244f3491c318818c2),(2,p 0x1b318c2a4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step10934 : Forces 17 181 11 [1,3,10,0,0,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

theorem step27178 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d931282eaa6394834618830c2),(4,p 0x10c283166d92d282eaa2394834618830c2),(12,p 0x10c273166d92d282a9a2394834518828c2),(8,p 0x10b6631665729282689e294824418820c2),(4,p 0xdb263165ca4a489e314a1c318818c2),(2,p 0x3663185494a479a294a1c318818c2)] ?_
  decide +kernel

theorem step27179 : Forces 17 181 12 [1,3,11,10,0,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step27180 : Forces 17 181 12 [1,3,0,10,11,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x861418b3ac9894174c9314418834618830c2),(322,p 0x861398b36c9694154c8314398834518828c2),(161,p 0x85d358b32b96941544831439882c518828c2),(162,p 0x85b318b32b96941344731431882c518828c2),(161,p 0xa52839ce)] ?_
  decide +kernel

theorem step27181 : Forces 17 181 12 [1,3,0,10,0,11,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(543,p 0x861418b36c98941728e622414834618830c2),(232,p 0x85d358b32b94941320e61e314824418820c2),(78,p 0x85b318b32b94941320e61e314824418820c2),(38,p 0x85b318b32b94941320e61e294824418820c2),(39,p 0x85b318b32b94941320e61a294824418820c2),(39,p 0x859318b2eb92941120e61a294824418820c2),(39,p 0x859318b2ea92941120e61a294824418820c2),(116,p 0x759318b2ea9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step49683 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,0,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step49684 : Forces 17 181 13 [1,3,12,10,0,0,11,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step49685 : Forces 17 181 13 [1,3,0,10,12,0,11,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(135,p 0x430a0c59b64c4a05a4e4c931441883c618830c2),(270,p 0x430a0c59b64b4a05a4e4c8314418834518828c2),(271,p 0x4309cc59964b4a05a4e4c8314398834518828c2),(270,p 0x42e9ac5995cb4a0524e44831439882c518828c2),(135,p 0xdb263165c94a4318c1c318818c2),(270,p 0x5294)] ?_
  decide +kernel

theorem step49686 : Forces 17 181 13 [1,3,0,10,0,12,11,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(182,p 0x430a0c59d64c4a05a4e29262641483c618830c2),(363,p 0x430a0c59b64c4a05a4e292622414834618830c2),(182,p 0x216cc62ccae4a5025271e314824418820c2),(364,p 0x216cc62ccae4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step49687 : Forces 17 181 13 [1,3,0,10,0,0,11,9,12,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(75,p 0x430a0c599314916a40b51c9a2394834518828c2),(827,p 0x4309cc599314916a40b51c9a239482c518828c2),(75,p 0x10b663165cb52489a294824418820c2),(226,p 0xeb263165ca52479a294824418820c2),(150,p 0xc630318c),(677,p 0x318c)] ?_
  decide +kernel

theorem step49688 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,12,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(515,p 0x430a0c58e628c98940b49caa2414834618830c2),(69,p 0x42e9ac58c628b96940949c89e31482c518828c2),(35,p 0x42d98c58c628b96940949c89e31482c518828c2),(206,p 0x42d98c58c628b94940949c89e31482c418820c2),(206,p 0x42d98c58c628b94940949c89a294824418820c2),(34,p 0xeb263165494a079a294824418820c2)] ?_
  decide +kernel

theorem step49689 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,0,6,12,0,8,5,2] [] Required := by
  refine priced 10003 [(157,p 0x42835841ab3ac98940c49cba641483c718838c2),(278,p 0x42835841ab36c98940b49c9a2414834618830c2),(302,p 0x42835841ab36c98940b49c9a239482c518828c2),(265,p 0x6b5a5d325281e294a24418820c2)] ?_
  decide +kernel

theorem step49690 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,0,6,0,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step27182 : Forces 17 181 12 [1,3,0,10,0,0,11,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49684⟩, True.intro⟩, step49685⟩, step49686⟩, True.intro⟩, True.intro⟩, step49687⟩, step49688⟩, True.intro⟩, step49689⟩, step49690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27183 : Forces 17 181 12 [1,3,0,10,0,0,0,9,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(309,p 0x861418b36629231482eaa6414834618830c2),(266,p 0x861418b36629231482e9a2394834618830c2),(68,p 0x861398b32629231482e9a239482c518828c2),(23,p 0x85b318b325a922d482689a31482c418820c2),(334,p 0x85b318b2e5a9229482689a294824418820c2),(3,p 0x3ec98c5972d492679a294824418820c2),(48,p 0x36c98c5972d4926796294824418820c2),(3,p 0x36c98c597294926796294824418820c2)] ?_
  decide +kernel

theorem step27184 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861418b1cc51931282eaa2414834618830c2),(85,p 0x85d358b18c5172d282689e31482c518828c2),(86,p 0x85b318b18c5172d282689e31482c518828c2),(171,p 0x85b318b18c51729282689e314824418820c2),(171,p 0x85b318b18c51729282689a294824418820c2),(85,p 0xd98c6094a489a294a1c318818c2)] ?_
  decide +kernel

theorem step27185 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 9999 [(385,p 0x8506b083566d931282e9a2414834618830c2),(384,p 0x8506b083566d931282e9a2394834518828c2),(385,p 0x5c94a489a294a1c318818c2),(384,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step27186 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,0,6,0,11,8,5,2] [] Required := by
  refine priced 10001 [(122,p 0x4283167592d282eaa6414834618830c2),(406,p 0x4283166d92d282eaa2394834618830c2),(163,p 0x4283166d92d282e9a239482c518828c2),(163,p 0x3663165d72d282689a314824418820c2),(203,p 0x3263165d325282679a294824418820c2)] ?_
  decide +kernel

theorem step10935 : Forces 17 181 11 [1,3,0,10,0,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step27178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27179⟩, True.intro⟩, step27180⟩, step27181⟩, step27182⟩, True.intro⟩, step27183⟩, step27184⟩, True.intro⟩, step27185⟩, step27186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
