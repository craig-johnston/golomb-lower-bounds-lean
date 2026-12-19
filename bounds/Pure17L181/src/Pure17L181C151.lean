import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34947 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,10,9,0,0,5,6,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step34948 : Forces 17 181 13 [1,3,12,0,0,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c84206962108)] ?_
  decide +kernel

theorem step75234 : Forces 17 181 15 [1,3,0,12,0,0,7,0,0,10,9,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step75235 : Forces 17 181 15 [1,3,14,12,0,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step94276 : Forces 17 181 16 [1,3,0,12,14,0,7,0,0,10,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step94277 : Forces 17 181 16 [1,3,15,12,14,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step94278 : Forces 17 181 16 [1,3,0,12,14,15,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 10004 [(104,p 0x2185062c83146d9310716830a41442083c718838c2),(313,p 0x2185062c83146d92d0714830941442083c718838c2),(520,p 0x85b318b18c51754941c420c24418820c2),(157,p 0x1d64c62caa2420e24318818c2)] ?_
  decide +kernel

theorem step118976 : Forces 17 181 17 [1,3,0,12,14,0,7,15,0,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step118977 : Forces 17 181 17 [1,3,16,12,14,0,7,15,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118978 : Forces 17 181 17 [1,3,0,12,14,16,7,15,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938a4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118979 : Forces 17 181 17 [1,3,0,12,14,0,7,15,16,10,9,0,0,5,6,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step118980 : Forces 17 181 17 [1,3,0,12,14,0,7,15,0,10,9,16,0,5,6,2] [] Required := by
  refine priced 10002 [(263,p 0x10a0d6106ac835464c4a0624e54931441883c718838c2),(351,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(88,p 0x8506b0735664b4a0524e44831439882c518828c2),(702,p 0x1ad68a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step118981 : Forces 17 181 17 [1,3,0,12,14,0,7,15,0,10,9,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731464b4a05a4e4c831439882c518828c2),(5,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step94279 : Forces 17 181 16 [1,3,0,12,14,0,7,15,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118977⟩, True.intro⟩, True.intro⟩, step118978⟩, True.intro⟩, True.intro⟩, step118979⟩, True.intro⟩, True.intro⟩, step118980⟩, step118981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118982 : Forces 17 181 17 [1,3,0,12,14,0,7,0,15,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118983 : Forces 17 181 17 [1,3,16,12,14,0,7,0,15,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step149548 : Forces 17 181 18 [1,3,0,12,14,16,7,0,15,10,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149549 : Forces 17 181 18 [1,3,17,12,14,16,7,0,15,10,9,0,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x216cc62c631454941c420c),(2,p 0x10b66316318a264a0e),(1,p 0x6d9318b22420e)] ?_
  decide +kernel

theorem step149550 : Forces 17 181 18 [1,3,0,12,14,16,7,17,15,10,9,0,0,5,6,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step149551 : Forces 17 181 18 [1,3,0,12,14,16,7,0,15,10,9,17,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step149552 : Forces 17 181 18 [1,3,0,12,14,16,7,0,15,10,9,0,17,5,6,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step118984 : Forces 17 181 17 [1,3,0,12,14,16,7,0,15,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149551⟩, step149552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118985 : Forces 17 181 17 [1,3,0,12,14,0,7,16,15,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118986 : Forces 17 181 17 [1,3,0,12,14,0,7,0,15,10,9,16,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step118987 : Forces 17 181 17 [1,3,0,12,14,0,7,0,15,10,9,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731431892e5a0e4c831439882c518828c2),(5,p 0x631844841c398c1c318818c2)] ?_
  decide +kernel

theorem step94280 : Forces 17 181 16 [1,3,0,12,14,0,7,0,15,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118983⟩, True.intro⟩, True.intro⟩, step118984⟩, True.intro⟩, step118985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118986⟩, step118987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94281 : Forces 17 181 16 [1,3,0,12,14,0,7,0,0,10,9,15,0,5,6,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(357,p 0x10a0d60e6accae520e44731439882c518828c2),(357,p 0x1ad69544841c398c1c318818c2),(358,p 0x990840631818c6)] ?_
  decide +kernel

theorem step94282 : Forces 17 181 16 [1,3,0,12,14,0,7,0,0,10,9,0,15,5,6,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step75236 : Forces 17 181 15 [1,3,0,12,14,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94277⟩, True.intro⟩, True.intro⟩, step94278⟩, True.intro⟩, step94279⟩, step94280⟩, True.intro⟩, True.intro⟩, step94281⟩, step94282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75237 : Forces 17 181 15 [1,3,0,12,0,14,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c590628db2620e2d062641483c718838c2),(1,p 0x42e98c58c628baa4a0e21061e314824418820c2),(2,p 0x42d98c58c628ba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94283 : Forces 17 181 16 [1,3,0,12,0,0,7,14,0,10,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step94284 : Forces 17 181 16 [1,3,15,12,0,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step118988 : Forces 17 181 17 [1,3,0,12,15,0,7,14,0,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step118989 : Forces 17 181 17 [1,3,16,12,15,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118990 : Forces 17 181 17 [1,3,0,12,15,16,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 10003 [(247,p 0x861418b20c519312818938b4984a4a3c718838c2),(247,p 0x430a0c58e628c96940b49c524c34618830c2),(494,p 0x216cc62c63145ca4a04a4e24418820c2),(123,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step118991 : Forces 17 181 17 [1,3,0,12,15,0,7,14,16,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118992 : Forces 17 181 17 [1,3,0,12,15,0,7,14,0,10,9,16,0,5,6,2] [] Required := by
  refine priced 9999 [(171,p 0x10a0d6106ac835464c4a0624e5c931441883c718838c2),(299,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(299,p 0x8506b0735664b4a05a4e4c831439882c518828c2),(684,p 0x1ad6894a4398c1c318818c2)] ?_
  decide +kernel

theorem step118993 : Forces 17 181 17 [1,3,0,12,15,0,7,14,0,10,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94285 : Forces 17 181 16 [1,3,0,12,15,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118989⟩, True.intro⟩, True.intro⟩, step118990⟩, True.intro⟩, True.intro⟩, step118991⟩, True.intro⟩, True.intro⟩, step118992⟩, step118993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94286 : Forces 17 181 16 [1,3,0,12,0,15,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 10003 [(351,p 0x2185062c831464c4a0624e2d262641483c718838c2),(702,p 0x10ba6316318a2e525025271e314824418820c2),(175,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step94287 : Forces 17 181 16 [1,3,0,12,0,0,7,14,15,10,9,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x861398b18c50c6249a239482c518828c2),(666,p 0x42d98c58c62889e294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step94288 : Forces 17 181 16 [1,3,0,12,0,0,7,14,0,10,9,15,0,5,6,2] [] Required := by
  refine priced 9999 [(171,p 0x2141ac20d5906a8c98940c49cba641483c718838c2),(598,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(684,p 0x6b5a25291e294a1c318818c2)] ?_
  decide +kernel

theorem step94289 : Forces 17 181 16 [1,3,0,12,0,0,7,14,0,10,9,0,15,5,6,2] [] Required := by
  refine priced 9999 [(333,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1000,p 0xe98c58c628b94940949c89e314824418820c2),(334,p 0x18c6094a479629481c318818c2),(333,p 0x1a294a)] ?_
  decide +kernel

theorem step75238 : Forces 17 181 15 [1,3,0,12,0,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94284⟩, True.intro⟩, step94285⟩, step94286⟩, True.intro⟩, True.intro⟩, step94287⟩, True.intro⟩, True.intro⟩, step94288⟩, step94289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94290 : Forces 17 181 16 [1,3,0,12,0,0,7,0,14,10,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step94291 : Forces 17 181 16 [1,3,15,12,0,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step118994 : Forces 17 181 17 [1,3,0,12,15,0,7,0,14,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118995 : Forces 17 181 17 [1,3,16,12,15,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step149553 : Forces 17 181 18 [1,3,0,12,15,16,7,0,14,10,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149554 : Forces 17 181 18 [1,3,17,12,15,16,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step149555 : Forces 17 181 18 [1,3,0,12,15,16,7,17,14,10,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step149556 : Forces 17 181 18 [1,3,0,12,15,16,7,0,14,10,9,17,0,5,6,2] [] Required := by
  refine collision 3 7 8 12 50 ?_
  decide +kernel

theorem step149557 : Forces 17 181 18 [1,3,0,12,15,16,7,0,14,10,9,0,17,5,6,2] [] Required := by
  refine priced 5000 [(263,p 0x21418b1ac50c624b948389418420a34518828c2),(395,p 0x6cc62c631454941c420c24418820c2)] ?_
  decide +kernel

theorem step118996 : Forces 17 181 17 [1,3,0,12,15,16,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149556⟩, step149557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118997 : Forces 17 181 17 [1,3,0,12,15,0,7,16,14,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118998 : Forces 17 181 17 [1,3,0,12,15,0,7,0,14,10,9,16,0,5,6,2] [] Required := by
  refine priced 9997 [(288,p 0x10a0d6106ac835439a932620e5c931441883c718838c2),(161,p 0x42835839ab2e5a0e4c831439882c518828c2),(256,p 0x42835839ab2e520e44731439882c518828c2),(641,p 0x6b5a44841c398c1c318818c2)] ?_
  decide +kernel

theorem step118999 : Forces 17 181 17 [1,3,0,12,15,0,7,0,14,10,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94292 : Forces 17 181 16 [1,3,0,12,15,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118995⟩, True.intro⟩, True.intro⟩, step118996⟩, True.intro⟩, step118997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118998⟩, step118999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94293 : Forces 17 181 16 [1,3,0,12,0,15,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine priced 9996 [(360,p 0x2185062c8314398932620e2d062641483c718838c2),(541,p 0x10b66316318a2a4a0e21061e314824418820c2),(180,p 0x859318b18c51321071e294824418820c2),(90,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step94294 : Forces 17 181 16 [1,3,0,12,0,0,7,15,14,10,9,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x861398b18c50c6249a239482c518828c2),(666,p 0x42d98c58c62889e294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step94295 : Forces 17 181 16 [1,3,0,12,0,0,7,0,14,10,9,15,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step94296 : Forces 17 181 16 [1,3,0,12,0,0,7,0,14,10,9,0,15,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x10a0c58e62863125cb41c9a239482c518828c2),(5,p 0x631844841c79629481c318818c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step75239 : Forces 17 181 15 [1,3,0,12,0,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94291⟩, True.intro⟩, step94292⟩, step94293⟩, True.intro⟩, step94294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94295⟩, step94296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75240 : Forces 17 181 15 [1,3,0,12,0,0,7,0,0,10,9,14,0,5,6,2] [] Required := by
  refine priced 10002 [(227,p 0x42835841ab20d51b64c41caa641483c718838c2),(455,p 0x42835839ab1ad5195ca41c9a239482c518828c2),(57,p 0x2141ac1cd59954a41c89e39482c518828c2),(511,p 0x6b5a55121071e294a1c318818c2),(57,p 0x6b5a4d121071e294a1c318818c2),(284,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step75241 : Forces 17 181 15 [1,3,0,12,0,0,7,0,0,10,9,0,14,5,6,2] [] Required := by
  refine collision 9 11 12 14 19 ?_
  decide +kernel

theorem step58548 : Forces 17 181 14 [1,3,0,12,0,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75235⟩, True.intro⟩, step75236⟩, step75237⟩, True.intro⟩, step75238⟩, step75239⟩, True.intro⟩, True.intro⟩, step75240⟩, step75241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34949 : Forces 17 181 13 [1,3,0,12,0,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58548
  decide +kernel

theorem step75242 : Forces 17 181 15 [1,3,0,0,12,0,7,0,0,10,9,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step75243 : Forces 17 181 15 [1,3,14,0,12,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step94297 : Forces 17 181 16 [1,3,0,14,12,0,7,0,0,10,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step94298 : Forces 17 181 16 [1,3,15,14,12,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step94299 : Forces 17 181 16 [1,3,0,14,12,15,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 10004 [(104,p 0x2185062c83146d9310716830a41442083c718838c2),(313,p 0x2185062c83146d92d0714830941442083c718838c2),(520,p 0x85b318b18c51754941c420c24418820c2),(157,p 0x1d64c62caa2420e24318818c2)] ?_
  decide +kernel

theorem step119000 : Forces 17 181 17 [1,3,0,14,12,0,7,15,0,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step119001 : Forces 17 181 17 [1,3,16,14,12,0,7,15,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step119002 : Forces 17 181 17 [1,3,0,14,12,16,7,15,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 10002 [(256,p 0x861418b20c51b312818938b498524a3c718838c2),(257,p 0x861418b20c519312816938b4984a4a3c718838c2),(769,p 0x74c63052521c318818c2)] ?_
  decide +kernel

theorem step119003 : Forces 17 181 17 [1,3,0,14,12,0,7,15,16,10,9,0,0,5,6,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step119004 : Forces 17 181 17 [1,3,0,14,12,0,7,15,0,10,9,16,0,5,6,2] [] Required := by
  refine priced 9999 [(171,p 0x10a0d6106ac835464c4a0624e5c931441883c718838c2),(299,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(299,p 0x8506b0735664b4a05a4e4c831439882c518828c2),(684,p 0x1ad6894a4398c1c318818c2)] ?_
  decide +kernel

theorem step119005 : Forces 17 181 17 [1,3,0,14,12,0,7,15,0,10,9,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731464b4a05a4e4c831439882c518828c2),(5,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step94300 : Forces 17 181 16 [1,3,0,14,12,0,7,15,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119001⟩, True.intro⟩, True.intro⟩, step119002⟩, True.intro⟩, True.intro⟩, step119003⟩, True.intro⟩, True.intro⟩, step119004⟩, step119005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119006 : Forces 17 181 17 [1,3,0,14,12,0,7,0,15,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step119007 : Forces 17 181 17 [1,3,16,14,12,0,7,0,15,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step119008 : Forces 17 181 17 [1,3,0,14,12,16,7,0,15,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x10c28316418a1ac4992d0716830a41442083c718838c2),(476,p 0x759318b22420e1c318818c2),(477,p 0x1d318c22420e1c318818c2)] ?_
  decide +kernel

theorem step119009 : Forces 17 181 17 [1,3,0,14,12,0,7,16,15,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step119010 : Forces 17 181 17 [1,3,0,14,12,0,7,0,15,10,9,16,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step119011 : Forces 17 181 17 [1,3,0,14,12,0,7,0,15,10,9,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731431892e5a0e4c831439882c518828c2),(5,p 0x631844841c398c1c318818c2)] ?_
  decide +kernel

theorem step94301 : Forces 17 181 16 [1,3,0,14,12,0,7,0,15,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119007⟩, True.intro⟩, True.intro⟩, step119008⟩, True.intro⟩, step119009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119010⟩, step119011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94302 : Forces 17 181 16 [1,3,0,14,12,0,7,0,0,10,9,15,0,5,6,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(357,p 0x10a0d60e6accae520e44731439882c518828c2),(357,p 0x1ad69544841c398c1c318818c2),(358,p 0x990840631818c6)] ?_
  decide +kernel

theorem step94303 : Forces 17 181 16 [1,3,0,14,12,0,7,0,0,10,9,0,15,5,6,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step75244 : Forces 17 181 15 [1,3,0,14,12,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94298⟩, True.intro⟩, True.intro⟩, step94299⟩, True.intro⟩, step94300⟩, step94301⟩, True.intro⟩, True.intro⟩, step94302⟩, step94303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75245 : Forces 17 181 15 [1,3,0,0,12,14,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(370,p 0x430a0c590628db2620e2d061482913c718838c2),(186,p 0x216cc62c63145d5250710830d24418820c2),(1111,p 0x759318b2a890838b1c318818c2)] ?_
  decide +kernel

theorem step94304 : Forces 17 181 16 [1,3,0,0,12,0,7,14,0,10,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step94305 : Forces 17 181 16 [1,3,15,0,12,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step119012 : Forces 17 181 17 [1,3,0,15,12,0,7,14,0,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step119013 : Forces 17 181 17 [1,3,16,15,12,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step119014 : Forces 17 181 17 [1,3,0,15,12,16,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 10002 [(256,p 0x861418b20c51b312818938b498524a3c718838c2),(257,p 0x861418b20c519312816938b4984a4a3c718838c2),(769,p 0x74c63052521c318818c2)] ?_
  decide +kernel

theorem step119015 : Forces 17 181 17 [1,3,0,15,12,0,7,14,16,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step119016 : Forces 17 181 17 [1,3,0,15,12,0,7,14,0,10,9,16,0,5,6,2] [] Required := by
  refine priced 9999 [(171,p 0x10a0d6106ac835464c4a0624e5c931441883c718838c2),(299,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(299,p 0x8506b0735664b4a05a4e4c831439882c518828c2),(684,p 0x1ad6894a4398c1c318818c2)] ?_
  decide +kernel

theorem step119017 : Forces 17 181 17 [1,3,0,15,12,0,7,14,0,10,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94306 : Forces 17 181 16 [1,3,0,15,12,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119013⟩, True.intro⟩, True.intro⟩, step119014⟩, True.intro⟩, True.intro⟩, step119015⟩, True.intro⟩, True.intro⟩, step119016⟩, step119017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94307 : Forces 17 181 16 [1,3,0,0,12,15,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine priced 9996 [(427,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(171,p 0x85b318b18c517292812938d24418820c2),(86,p 0x859318b14948b1c318818c2),(684,p 0x759318b14948b1c318818c2),(85,p 0x1d318c14948b1c318818c2)] ?_
  decide +kernel

theorem step94308 : Forces 17 181 16 [1,3,0,0,12,0,7,14,15,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(278,p 0x42d98c58c62888e628b24418820c2),(278,p 0x1b64c62c78c62891c318818c2)] ?_
  decide +kernel

theorem step94309 : Forces 17 181 16 [1,3,0,0,12,0,7,14,0,10,9,15,0,5,6,2] [] Required := by
  refine priced 10008 [(199,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(100,p 0x2141ac20d5906a8c98940b49ca9262913c718838c2),(398,p 0x2141ac1cd58d6a8c96940b49c990628f2c518828c2),(646,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step94310 : Forces 17 181 16 [1,3,0,0,12,0,7,14,0,10,9,0,15,5,6,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0c58e628c96940b49ca90628f2c518828c2),(889,p 0x3263165494a078c628b1c318818c2),(889,p 0xc98c58a4a478c62891c318818c2),(222,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step75246 : Forces 17 181 15 [1,3,0,0,12,0,7,14,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94305⟩, step94306⟩, True.intro⟩, step94307⟩, True.intro⟩, True.intro⟩, step94308⟩, True.intro⟩, True.intro⟩, step94309⟩, step94310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94311 : Forces 17 181 16 [1,3,0,0,12,0,7,0,14,10,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step94312 : Forces 17 181 16 [1,3,15,0,12,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step119018 : Forces 17 181 17 [1,3,0,15,12,0,7,0,14,10,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step119019 : Forces 17 181 17 [1,3,16,15,12,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step119020 : Forces 17 181 17 [1,3,0,15,12,16,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x10c28316418a1ac4992d0716830a41442083c718838c2),(476,p 0x759318b22420e1c318818c2),(477,p 0x1d318c22420e1c318818c2)] ?_
  decide +kernel

theorem step119021 : Forces 17 181 17 [1,3,0,15,12,0,7,16,14,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step119022 : Forces 17 181 17 [1,3,0,15,12,0,7,0,14,10,9,16,0,5,6,2] [] Required := by
  refine priced 9997 [(288,p 0x10a0d6106ac835439a932620e5c931441883c718838c2),(161,p 0x42835839ab2e5a0e4c831439882c518828c2),(256,p 0x42835839ab2e520e44731439882c518828c2),(641,p 0x6b5a44841c398c1c318818c2)] ?_
  decide +kernel

theorem step119023 : Forces 17 181 17 [1,3,0,15,12,0,7,0,14,10,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94313 : Forces 17 181 16 [1,3,0,15,12,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119019⟩, True.intro⟩, True.intro⟩, step119020⟩, True.intro⟩, step119021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119022⟩, step119023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94314 : Forces 17 181 16 [1,3,0,0,12,15,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(333,p 0x2185062c8314398932620e2d061482913c718838c2),(334,p 0x85b318b18c515250710830d24418820c2),(1000,p 0x1d64c62c890838b1c318818c2)] ?_
  decide +kernel

theorem step94315 : Forces 17 181 16 [1,3,0,0,12,0,7,15,14,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(278,p 0x42d98c58c62888e628b24418820c2),(278,p 0x1b64c62c78c62891c318818c2)] ?_
  decide +kernel

theorem step94316 : Forces 17 181 16 [1,3,0,0,12,0,7,0,14,10,9,15,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step94317 : Forces 17 181 16 [1,3,0,0,12,0,7,0,14,10,9,0,15,5,6,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0c58e62863125cb41ca90628f2c518828c2),(889,p 0x3263164c841c78c628b1c318818c2),(889,p 0x32631644841c78c62891c318818c2),(222,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step75247 : Forces 17 181 15 [1,3,0,0,12,0,7,0,14,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94312⟩, step94313⟩, True.intro⟩, step94314⟩, True.intro⟩, step94315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94316⟩, step94317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75248 : Forces 17 181 15 [1,3,0,0,12,0,7,0,0,10,9,14,0,5,6,2] [] Required := by
  refine priced 50 [(1,p 0x42835841ab20d51b64c41cb9462913c718838c2),(2,p 0x42835841ab1cd5195cb41c990628f34518828c2),(5,p 0x6b5a55121070e630b1c318818c2)] ?_
  decide +kernel

theorem step75249 : Forces 17 181 15 [1,3,0,0,12,0,7,0,0,10,9,0,14,5,6,2] [] Required := by
  refine collision 9 11 12 14 19 ?_
  decide +kernel

theorem step58549 : Forces 17 181 14 [1,3,0,0,12,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75243⟩, step75244⟩, True.intro⟩, step75245⟩, True.intro⟩, step75246⟩, step75247⟩, True.intro⟩, True.intro⟩, step75248⟩, step75249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34950 : Forces 17 181 13 [1,3,0,0,12,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58549
  decide +kernel

theorem step34951 : Forces 17 181 13 [1,3,0,0,0,12,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34952 : Forces 17 181 13 [1,3,0,0,0,0,7,12,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34953 : Forces 17 181 13 [1,3,0,0,0,0,7,0,12,10,9,0,0,5,6,2] [] Required := by
  refine priced 10001 [(290,p 0x861418b20c50e624c9883975513c718838c2),(145,p 0x861398b1ac50c624b96839344f2c518828c2),(579,p 0x42d98c58c628a92838f3cb24418820c2),(290,p 0x1b318c10840f2c91c318818c2),(435,p 0x162108)] ?_
  decide +kernel

theorem step34954 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,10,9,12,0,5,6,2] [] Required := by
  refine priced 10008 [(105,p 0x8506b0835641aa3ac9883974d13c718838c2),(106,p 0x8506b0835641aa32c9883954d13c718838c2),(421,p 0x8506b0835639aa32b96839344f34518828c2),(315,p 0x35ad2a890838f2c91c318818c2),(211,p 0xd6b4990840d2c91c318818c2),(1053,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step34955 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,10,9,0,12,5,6,2] [] Required := by
  refine priced 10000 [(148,p 0x428316418a32c9683954cf34618830c2),(51,p 0x428316358a32b96839544f34618830c2),(100,p 0x427b16318a32b96839344f34518828c2),(244,p 0x427316318a32b94839344f34518828c2),(99,p 0x427316318a32b94839344f2c518828c2),(300,p 0x3a6316318a2ea9283913cd24418820c2),(191,p 0x19318b2a990838f34b24318818c2),(4,p 0x19318b2a990838f34b1c318818c2),(4,p 0x19318b2a890838f34b1c318818c2),(144,p 0x19318b2a890838f3491c318818c2),(78,p 0xc630990840d2c91c318818c2),(27,p 0x18c61321081a59218c6)] ?_
  decide +kernel

theorem step17442 : Forces 17 181 12 [1,3,0,0,0,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step34947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34948⟩, step34949⟩, step34950⟩, step34951⟩, True.intro⟩, step34952⟩, step34953⟩, True.intro⟩, True.intro⟩, step34954⟩, step34955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7025 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,10,9,0,0,5,6,2] [] Required := by
  refine advance 13 15 ?_ step17442
  decide +kernel

theorem step7026 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,0,9,10,0,5,6,2] [] Required := by
  refine priced 10001 [(185,p 0x10a0d6106ad0bac9883974d13c718838c2),(185,p 0x10a0d6106acdb2c96839344f34518828c2),(371,p 0x10a0d60f6accb2b94839344f34518828c2),(185,p 0xd6b4aa6890838f2c91c318818c2),(185,p 0xaa6890838f2c91c318818c2),(185,p 0x2a990840d2c91c318818c2),(185,p 0x5494a42108)] ?_
  decide +kernel

theorem step7027 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,0,9,0,10,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x85062d0b2c9683954cf34618830c2),(51,p 0x85062cdb2b96839544f34618830c2),(100,p 0x84f62ccb2b96839344f34518828c2),(244,p 0x84e62ccb2b94839344f34518828c2),(99,p 0x84e62ccb2b94839344f2c518828c2),(300,p 0x74c62ccaea9283913cd24418820c2),(191,p 0x64c62cbaa990838f34b24318818c2),(4,p 0x64c62cbaa990838f34b1c318818c2),(4,p 0x64c62cbaa890838f34b1c318818c2),(144,p 0x64c62cbaa890838f3491c318818c2),(78,p 0x318c2a990840d2c91c318818c2),(27,p 0x631855321081a59218c6)] ?_
  decide +kernel

theorem step7028 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,0,0,9,0,5,6,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db2c9683954cf34618830c2),(4,p 0x2141ac42db2b96839544f34618830c2),(12,p 0x2141ac3adb2b94839344f34518828c2),(8,p 0x2135ac32caea9283913cb24418820c2),(4,p 0x35ad32baa890838f3491c318818c2),(2,p 0xd6b4baa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step7029 : Forces 17 181 11 [1,3,10,0,0,0,7,0,0,0,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step7030 : Forces 17 181 11 [1,3,0,10,0,0,7,0,0,0,0,9,0,5,6,2] [] Required := by
  refine priced 10005 [(174,p 0x10a0d62185964c41caa641483c718838c2),(348,p 0x10a0d61d6595ca41c9a239482c518828c2),(348,p 0x10a0d61d65954a41c99e39482c518828c2),(87,p 0xe9ad6196554c841c89a294824418820c2),(521,p 0xbaa990840631818c6),(87,p 0x17294a10840631818c6)] ?_
  decide +kernel

theorem step7031 : Forces 17 181 11 [1,3,0,0,10,0,7,0,0,0,0,9,0,5,6,2] [] Required := by
  refine priced 9993 [(169,p 0x10a0d62185b64c41ca9462913c718838c2),(339,p 0x10a0d61d6d95ca41c990628f34518828c2),(339,p 0x10a0d61d6595ca41c990628f2c518828c2),(339,p 0x5d54c8420318c1c318818c2)] ?_
  decide +kernel

theorem step7032 : Forces 17 181 11 [1,3,0,0,0,10,7,0,0,0,0,9,0,5,6,2] [] Required := by
  refine priced 125 [(1,p 0x10a0d62185b64c41c5a0c5533c718838c2),(5,p 0x10a0d61d65954a41c4a0c44f2c518828c2),(6,p 0x10a0d61b65754941c420c3cd24418820c2),(4,p 0xd6b4caeaa2420e3491c318818c2),(17,p 0x5d54c842059218c6)] ?_
  decide +kernel

theorem step7033 : Forces 17 181 11 [1,3,0,0,0,0,7,10,0,0,0,9,0,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0d61d6d92d2814939344f2c518828c2),(476,p 0x10a0d61d6592d2814939344f2c518828c2),(477,p 0x32a92948f2c91c318818c2),(476,p 0xa528318c)] ?_
  decide +kernel

theorem step7034 : Forces 17 181 11 [1,3,0,0,0,0,7,0,10,0,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(149,p 0x10a0d6217cd524c9883954d13c718838c2),(597,p 0x10a0d61d64c524b94839344f2c518828c2),(150,p 0x10a0d61b64c524a9483933cd2c418820c2),(298,p 0x6b5a655294910840f2c91c318818c2),(149,p 0x655294910840f2c91c318818c2)] ?_
  decide +kernel

theorem step34956 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,10,0,9,0,5,6,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step34957 : Forces 17 181 13 [1,3,12,0,0,0,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step34958 : Forces 17 181 13 [1,3,0,12,0,0,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 10000 [(90,p 0x8506b10a0b51b64c41caa641483c718838c2),(631,p 0x8506b0e98b5195ca41c9a239482c518828c2),(180,p 0x8506b0e98b51954a41c99e39482c518828c2),(180,p 0x35ad325ad455121071e294a1c318818c2),(180,p 0x35ad325ad44d121071e294a1c318818c2),(90,p 0x16b59321081e294a1c318818c2),(361,p 0x318c)] ?_
  decide +kernel

theorem step34959 : Forces 17 181 13 [1,3,0,0,12,0,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 10004 [(61,p 0x8506b10a0b51b64c41ca9462913c718838c2),(606,p 0x8506b0e98b5195ca41c990628f2c518828c2),(242,p 0x8506b0e98b51954a41c890628f2c518828c2),(485,p 0xd6b4c96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75250 : Forces 17 181 15 [1,3,0,0,0,12,7,0,0,10,0,9,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step75251 : Forces 17 181 15 [1,3,14,0,0,12,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step75252 : Forces 17 181 15 [1,3,0,14,0,12,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 10003 [(233,p 0x4283588505a8db2620e29062641483c718838c2),(232,p 0x42835874c5a8cae520e25062239482c518828c2),(465,p 0x42835864c5a8baa4a0e21061e314824418820c2),(233,p 0x5ad64c8420294a1c318818c2),(930,p 0xb5ac990840529418c6)] ?_
  decide +kernel

theorem step75253 : Forces 17 181 15 [1,3,0,0,14,12,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 10003 [(167,p 0x4283588505a8eb2620e2d061482913c718838c2),(666,p 0x42835874c5a8caa520e250610828f2c518828c2),(334,p 0x1ad6992d6a2a89083891c318818c2),(166,p 0x2d6b2689083891c318818c2)] ?_
  decide +kernel

theorem step75254 : Forces 17 181 15 [1,3,0,0,0,12,7,14,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 10003 [(178,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(89,p 0x4283588505a8c98940b49c524c4d13c718838c2),(355,p 0x42835874c5a8c96940a49c4a4c44f2c518828c2),(267,p 0x2139ac3262d45ca4a04a4e3cb24418820c2),(400,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step75255 : Forces 17 181 15 [1,3,0,0,0,12,7,0,14,10,0,9,0,5,6,2] [] Required := by
  refine priced 9999 [(227,p 0x4283588505a872d264c41c5a0c5513c718838c2),(228,p 0x42835874c5a862d254a41c4a0c44f2c518828c2),(454,p 0x42835864c5a85ad254941c420c3cd24418820c2),(341,p 0xb5ac42102c91c318818c2),(795,p 0x16b58842059218c6)] ?_
  decide +kernel

theorem step75256 : Forces 17 181 15 [1,3,0,0,0,12,7,0,0,10,14,9,0,5,6,2] [] Required := by
  refine priced 10007 [(276,p 0x42835841ab20d51d64c41c5a0c5513c718838c2),(204,p 0x42835841ab20d51964b41c520c4513c718838c2),(120,p 0x2141ac1ad59754941c420c3cd24418820c2),(695,p 0xd6b4aa2420e2c91c318818c2),(72,p 0x84202108)] ?_
  decide +kernel

theorem step75257 : Forces 17 181 15 [1,3,0,0,0,12,7,0,0,10,0,9,14,5,6,2] [] Required := by
  refine collision 5 7 12 14 19 ?_
  decide +kernel

theorem step58550 : Forces 17 181 14 [1,3,0,0,0,12,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step75250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75251⟩, step75252⟩, step75253⟩, True.intro⟩, True.intro⟩, step75254⟩, step75255⟩, True.intro⟩, step75256⟩, True.intro⟩, step75257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34960 : Forces 17 181 13 [1,3,0,0,0,12,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58550
  decide +kernel

theorem step34961 : Forces 17 181 13 [1,3,0,0,0,0,7,12,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 10000 [(180,p 0x8506b10a0b51931281693954d134618830c2),(631,p 0x8506b0e98b5192d2814939344f2c518828c2),(45,p 0x84e6b0c98b51729281293913cb24418820c2),(90,p 0x84e6b0c98b51529281293913cb24418820c2),(90,p 0x192d6a12948f2c91c318818c2),(360,p 0x2d6b12948f2c91c318818c2),(45,p 0x16b5863182108)] ?_
  decide +kernel

theorem step34962 : Forces 17 181 13 [1,3,0,0,0,0,7,0,12,10,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(149,p 0x8506b10a0b50e5a4c9883975513c718838c2),(448,p 0x8506b0e98b50c5a4b94839344f2c518828c2),(149,p 0x8506b0e98b50c5a4b9483933cf2c518828c2),(150,p 0x8506b0d98b50c5a4a9483913cd2c418820c2),(447,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step34963 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,10,12,9,0,5,6,2] [] Required := by
  refine priced 10008 [(105,p 0x8506b0835641aa3ac9883974d13c718838c2),(106,p 0x8506b0835641aa32c9883954d13c718838c2),(421,p 0x8506b0835639aa32b96839344f34518828c2),(315,p 0x35ad2a890838f2c91c318818c2),(211,p 0xd6b4990840d2c91c318818c2),(1053,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step34964 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,10,0,9,12,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step17443 : Forces 17 181 12 [1,3,0,0,0,0,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step34956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34957⟩, step34958⟩, step34959⟩, step34960⟩, True.intro⟩, step34961⟩, step34962⟩, True.intro⟩, step34963⟩, True.intro⟩, step34964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7035 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,10,0,9,0,5,6,2] [] Required := by
  refine advance 13 15 ?_ step17443
  decide +kernel

theorem step7036 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,0,10,9,0,5,6,2] [] Required := by
  refine priced 10001 [(185,p 0x10a0d6106ad0bac9883974d13c718838c2),(185,p 0x10a0d6106acdb2c96839344f34518828c2),(371,p 0x10a0d60f6accb2b94839344f34518828c2),(185,p 0xd6b4aa6890838f2c91c318818c2),(185,p 0xaa6890838f2c91c318818c2),(185,p 0x2a990840d2c91c318818c2),(185,p 0x5494a42108)] ?_
  decide +kernel

theorem step7037 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,0,0,9,10,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x42db2c9683954cf34618830c2),(4,p 0x42db2b96839544f34618830c2),(12,p 0x3adb2b94839344f34518828c2),(8,p 0x32caea9283913cb24418820c2),(4,p 0x32baa890838f3491c318818c2),(2,p 0xbaa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step2962 : Forces 17 181 10 [1,3,0,0,0,0,7,0,0,0,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step7028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7029⟩, step7030⟩, step7031⟩, step7032⟩, True.intro⟩, step7033⟩, step7034⟩, step7035⟩, step7036⟩, True.intro⟩, step7037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
