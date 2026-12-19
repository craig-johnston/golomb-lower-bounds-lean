import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34902 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,9,10,0,0,5,6,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step34903 : Forces 17 181 13 [1,3,12,0,0,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c84206962108)] ?_
  decide +kernel

theorem step75154 : Forces 17 181 15 [1,3,0,12,0,0,7,0,0,9,10,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step75155 : Forces 17 181 15 [1,3,14,12,0,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step94129 : Forces 17 181 16 [1,3,0,12,14,0,7,0,0,9,10,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step94130 : Forces 17 181 16 [1,3,15,12,14,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step94131 : Forces 17 181 16 [1,3,0,12,14,15,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 10004 [(104,p 0x2185062c83146d9310716830a41442083c718838c2),(313,p 0x2185062c83146d92d0714830941442083c718838c2),(520,p 0x85b318b18c51754941c420c24418820c2),(157,p 0x1d64c62caa2420e24318818c2)] ?_
  decide +kernel

theorem step118796 : Forces 17 181 17 [1,3,0,12,14,0,7,15,0,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step118797 : Forces 17 181 17 [1,3,16,12,14,0,7,15,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118798 : Forces 17 181 17 [1,3,0,12,14,16,7,15,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938a4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118799 : Forces 17 181 17 [1,3,0,12,14,0,7,15,16,9,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863124c831439882c518828c2),(666,p 0x10b66316318a22398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step118800 : Forces 17 181 17 [1,3,0,12,14,0,7,15,0,9,10,16,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step118801 : Forces 17 181 17 [1,3,0,12,14,0,7,15,0,9,10,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731464b4a05a4e4c831439882c518828c2),(5,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step94132 : Forces 17 181 16 [1,3,0,12,14,0,7,15,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118797⟩, True.intro⟩, True.intro⟩, step118798⟩, True.intro⟩, True.intro⟩, step118799⟩, True.intro⟩, True.intro⟩, step118800⟩, step118801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118802 : Forces 17 181 17 [1,3,0,12,14,0,7,0,15,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118803 : Forces 17 181 17 [1,3,16,12,14,0,7,0,15,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step149448 : Forces 17 181 18 [1,3,0,12,14,16,7,0,15,9,10,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149449 : Forces 17 181 18 [1,3,17,12,14,16,7,0,15,9,10,0,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x216cc62c631454941c420c),(2,p 0x10b66316318a264a0e),(1,p 0x6d9318b22420e)] ?_
  decide +kernel

theorem step149450 : Forces 17 181 18 [1,3,0,12,14,16,7,17,15,9,10,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step149451 : Forces 17 181 18 [1,3,0,12,14,16,7,0,15,9,10,17,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1ad499310716830941442083c718838c2),(256,p 0x41ad26420e24418820c2),(257,p 0x35ad22420e1c318818c2)] ?_
  decide +kernel

theorem step149452 : Forces 17 181 18 [1,3,0,12,14,16,7,0,15,9,10,0,17,5,6,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step118804 : Forces 17 181 17 [1,3,0,12,14,16,7,0,15,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149451⟩, step149452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118805 : Forces 17 181 17 [1,3,0,12,14,0,7,16,15,9,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863124c831439882c518828c2),(666,p 0x10b66316318a22398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step118806 : Forces 17 181 17 [1,3,0,12,14,0,7,0,15,9,10,16,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step118807 : Forces 17 181 17 [1,3,0,12,14,0,7,0,15,9,10,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731431892e5a0e4c831439882c518828c2),(5,p 0x631844841c398c1c318818c2)] ?_
  decide +kernel

theorem step94133 : Forces 17 181 16 [1,3,0,12,14,0,7,0,15,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118803⟩, True.intro⟩, True.intro⟩, step118804⟩, True.intro⟩, step118805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118806⟩, step118807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94134 : Forces 17 181 16 [1,3,0,12,14,0,7,0,0,9,10,15,0,5,6,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(357,p 0x10a0d60e6accae520e44731439882c518828c2),(357,p 0x1ad69544841c398c1c318818c2),(358,p 0x990840631818c6)] ?_
  decide +kernel

theorem step94135 : Forces 17 181 16 [1,3,0,12,14,0,7,0,0,9,10,0,15,5,6,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step75156 : Forces 17 181 15 [1,3,0,12,14,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94130⟩, True.intro⟩, True.intro⟩, step94131⟩, True.intro⟩, step94132⟩, step94133⟩, True.intro⟩, True.intro⟩, step94134⟩, step94135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75157 : Forces 17 181 15 [1,3,0,12,0,14,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c590628db2620e2d062641483c718838c2),(1,p 0x42e98c58c628baa4a0e21061e314824418820c2),(2,p 0x42d98c58c628ba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94136 : Forces 17 181 16 [1,3,0,12,0,0,7,14,0,9,10,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step94137 : Forces 17 181 16 [1,3,15,12,0,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step118808 : Forces 17 181 17 [1,3,0,12,15,0,7,14,0,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step118809 : Forces 17 181 17 [1,3,16,12,15,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118810 : Forces 17 181 17 [1,3,0,12,15,16,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 10003 [(247,p 0x861418b20c519312818938b4984a4a3c718838c2),(247,p 0x430a0c58e628c96940b49c524c34618830c2),(494,p 0x216cc62c63145ca4a04a4e24418820c2),(123,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step118811 : Forces 17 181 17 [1,3,0,12,15,0,7,14,16,9,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863124c831439882c518828c2),(666,p 0x10b66316318a22398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step149453 : Forces 17 181 18 [1,3,0,12,15,0,7,14,0,9,10,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step149454 : Forces 17 181 18 [1,3,17,12,15,0,7,14,0,9,10,16,0,5,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step149455 : Forces 17 181 18 [1,3,0,12,15,17,7,14,0,9,10,16,0,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d519312818938b4984a4a3c718838c2),(1,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step149456 : Forces 17 181 18 [1,3,0,12,15,0,7,14,17,9,10,16,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step149457 : Forces 17 181 18 [1,3,0,12,15,0,7,14,0,9,10,16,17,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step118812 : Forces 17 181 17 [1,3,0,12,15,0,7,14,0,9,10,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step149453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149454⟩, True.intro⟩, True.intro⟩, step149455⟩, True.intro⟩, True.intro⟩, step149456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118813 : Forces 17 181 17 [1,3,0,12,15,0,7,14,0,9,10,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94138 : Forces 17 181 16 [1,3,0,12,15,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118809⟩, True.intro⟩, True.intro⟩, step118810⟩, True.intro⟩, True.intro⟩, step118811⟩, True.intro⟩, True.intro⟩, step118812⟩, step118813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94139 : Forces 17 181 16 [1,3,0,12,0,15,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 10003 [(351,p 0x2185062c831464c4a0624e2d262641483c718838c2),(702,p 0x10ba6316318a2e525025271e314824418820c2),(175,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step94140 : Forces 17 181 16 [1,3,0,12,0,0,7,14,15,9,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x861398b18c50c6249a239482c518828c2),(666,p 0x42d98c58c62889e294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step94141 : Forces 17 181 16 [1,3,0,12,0,0,7,14,0,9,10,15,0,5,6,2] [] Required := by
  refine priced 9999 [(171,p 0x2141ac20d5906a8c98940c49cba641483c718838c2),(598,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(684,p 0x6b5a25291e294a1c318818c2)] ?_
  decide +kernel

theorem step94142 : Forces 17 181 16 [1,3,0,12,0,0,7,14,0,9,10,0,15,5,6,2] [] Required := by
  refine priced 9999 [(333,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1000,p 0xe98c58c628b94940949c89e314824418820c2),(334,p 0x18c6094a479629481c318818c2),(333,p 0x1a294a)] ?_
  decide +kernel

theorem step75158 : Forces 17 181 15 [1,3,0,12,0,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94137⟩, True.intro⟩, step94138⟩, step94139⟩, True.intro⟩, True.intro⟩, step94140⟩, True.intro⟩, True.intro⟩, step94141⟩, step94142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94143 : Forces 17 181 16 [1,3,0,12,0,0,7,0,14,9,10,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step94144 : Forces 17 181 16 [1,3,15,12,0,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step118814 : Forces 17 181 17 [1,3,0,12,15,0,7,0,14,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118815 : Forces 17 181 17 [1,3,16,12,15,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118816 : Forces 17 181 17 [1,3,0,12,15,16,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step118817 : Forces 17 181 17 [1,3,0,12,15,0,7,16,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step149458 : Forces 17 181 18 [1,3,0,12,15,0,7,0,14,9,10,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step149459 : Forces 17 181 18 [1,3,17,12,15,0,7,0,14,9,10,16,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step149460 : Forces 17 181 18 [1,3,0,12,15,17,7,0,14,9,10,16,0,5,6,2] [] Required := by
  refine priced 10004 [(435,p 0x8506b0835641aa1cd499310716830941442083c718838c2),(145,p 0x8506b073565ca41c420c2c518828c2),(724,p 0x35ad22420e1c318818c2)] ?_
  decide +kernel

theorem step149461 : Forces 17 181 18 [1,3,0,12,15,0,7,17,14,9,10,16,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073564c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step149462 : Forces 17 181 18 [1,3,0,12,15,0,7,0,14,9,10,16,17,5,6,2] [] Required := by
  refine collision 8 11 11 13 33 ?_
  decide +kernel

theorem step118818 : Forces 17 181 17 [1,3,0,12,15,0,7,0,14,9,10,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step149458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149459⟩, True.intro⟩, True.intro⟩, step149460⟩, True.intro⟩, step149461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118819 : Forces 17 181 17 [1,3,0,12,15,0,7,0,14,9,10,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94145 : Forces 17 181 16 [1,3,0,12,15,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118815⟩, True.intro⟩, True.intro⟩, step118816⟩, True.intro⟩, step118817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118818⟩, step118819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94146 : Forces 17 181 16 [1,3,0,12,0,15,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine priced 9996 [(360,p 0x2185062c8314398932620e2d062641483c718838c2),(541,p 0x10b66316318a2a4a0e21061e314824418820c2),(180,p 0x859318b18c51321071e294824418820c2),(90,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step94147 : Forces 17 181 16 [1,3,0,12,0,0,7,15,14,9,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x861398b18c50c6249a239482c518828c2),(666,p 0x42d98c58c62889e294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step94148 : Forces 17 181 16 [1,3,0,12,0,0,7,0,14,9,10,15,0,5,6,2] [] Required := by
  refine priced 9999 [(303,p 0x2141ac20d5906a8735264c41cba641483c718838c2),(227,p 0x8506b073565ca41c89e39482c518828c2),(379,p 0x426b5854941c89e294824418820c2),(379,p 0x6b5a44841c79629481c318818c2)] ?_
  decide +kernel

theorem step94149 : Forces 17 181 16 [1,3,0,12,0,0,7,0,14,9,10,0,15,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x10a0c58e62863125cb41c9a239482c518828c2),(5,p 0x631844841c79629481c318818c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step75159 : Forces 17 181 15 [1,3,0,12,0,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94144⟩, True.intro⟩, step94145⟩, step94146⟩, True.intro⟩, step94147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94148⟩, step94149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75160 : Forces 17 181 15 [1,3,0,12,0,0,7,0,0,9,10,14,0,5,6,2] [] Required := by
  refine priced 10004 [(230,p 0x42835841ab20d51d64c41cba641483c718838c2),(345,p 0x42835841ab1cd5195cb41c9a2394834518828c2),(1034,p 0x1ad69544841c79629481c318818c2)] ?_
  decide +kernel

theorem step75161 : Forces 17 181 15 [1,3,0,12,0,0,7,0,0,9,10,0,14,5,6,2] [] Required := by
  refine collision 9 11 12 14 19 ?_
  decide +kernel

theorem step58538 : Forces 17 181 14 [1,3,0,12,0,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75155⟩, True.intro⟩, step75156⟩, step75157⟩, True.intro⟩, step75158⟩, step75159⟩, True.intro⟩, True.intro⟩, step75160⟩, step75161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34904 : Forces 17 181 13 [1,3,0,12,0,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58538
  decide +kernel

theorem step75162 : Forces 17 181 15 [1,3,0,0,12,0,7,0,0,9,10,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step75163 : Forces 17 181 15 [1,3,14,0,12,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step94150 : Forces 17 181 16 [1,3,0,14,12,0,7,0,0,9,10,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step94151 : Forces 17 181 16 [1,3,15,14,12,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step94152 : Forces 17 181 16 [1,3,0,14,12,15,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 10004 [(104,p 0x2185062c83146d9310716830a41442083c718838c2),(313,p 0x2185062c83146d92d0714830941442083c718838c2),(520,p 0x85b318b18c51754941c420c24418820c2),(157,p 0x1d64c62caa2420e24318818c2)] ?_
  decide +kernel

theorem step118820 : Forces 17 181 17 [1,3,0,14,12,0,7,15,0,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step118821 : Forces 17 181 17 [1,3,16,14,12,0,7,15,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118822 : Forces 17 181 17 [1,3,0,14,12,16,7,15,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938a4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118823 : Forces 17 181 17 [1,3,0,14,12,0,7,15,16,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118824 : Forces 17 181 17 [1,3,0,14,12,0,7,15,0,9,10,16,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step118825 : Forces 17 181 17 [1,3,0,14,12,0,7,15,0,9,10,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731464b4a05a4e4c831439882c518828c2),(5,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step94153 : Forces 17 181 16 [1,3,0,14,12,0,7,15,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118821⟩, True.intro⟩, True.intro⟩, step118822⟩, True.intro⟩, True.intro⟩, step118823⟩, True.intro⟩, True.intro⟩, step118824⟩, step118825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118826 : Forces 17 181 17 [1,3,0,14,12,0,7,0,15,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118827 : Forces 17 181 17 [1,3,16,14,12,0,7,0,15,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118828 : Forces 17 181 17 [1,3,0,14,12,16,7,0,15,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x10c28316418a1ac4992d0716830a41442083c718838c2),(476,p 0x759318b22420e1c318818c2),(477,p 0x1d318c22420e1c318818c2)] ?_
  decide +kernel

theorem step118829 : Forces 17 181 17 [1,3,0,14,12,0,7,16,15,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118830 : Forces 17 181 17 [1,3,0,14,12,0,7,0,15,9,10,16,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step118831 : Forces 17 181 17 [1,3,0,14,12,0,7,0,15,9,10,0,16,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731431892e5a0e4c831439882c518828c2),(5,p 0x631844841c398c1c318818c2)] ?_
  decide +kernel

theorem step94154 : Forces 17 181 16 [1,3,0,14,12,0,7,0,15,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118827⟩, True.intro⟩, True.intro⟩, step118828⟩, True.intro⟩, step118829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118830⟩, step118831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94155 : Forces 17 181 16 [1,3,0,14,12,0,7,0,0,9,10,15,0,5,6,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(357,p 0x10a0d60e6accae520e44731439882c518828c2),(357,p 0x1ad69544841c398c1c318818c2),(358,p 0x990840631818c6)] ?_
  decide +kernel

theorem step94156 : Forces 17 181 16 [1,3,0,14,12,0,7,0,0,9,10,0,15,5,6,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step75164 : Forces 17 181 15 [1,3,0,14,12,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94151⟩, True.intro⟩, True.intro⟩, step94152⟩, True.intro⟩, step94153⟩, step94154⟩, True.intro⟩, True.intro⟩, step94155⟩, step94156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75165 : Forces 17 181 15 [1,3,0,0,12,14,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(370,p 0x430a0c590628db2620e2d061482913c718838c2),(186,p 0x216cc62c63145d5250710830d24418820c2),(1111,p 0x759318b2a890838b1c318818c2)] ?_
  decide +kernel

theorem step94157 : Forces 17 181 16 [1,3,0,0,12,0,7,14,0,9,10,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step94158 : Forces 17 181 16 [1,3,15,0,12,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step118832 : Forces 17 181 17 [1,3,0,15,12,0,7,14,0,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step118833 : Forces 17 181 17 [1,3,16,15,12,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118834 : Forces 17 181 17 [1,3,0,15,12,16,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 10002 [(256,p 0x861418b20c51b312818938b498524a3c718838c2),(257,p 0x861418b20c519312816938b4984a4a3c718838c2),(769,p 0x74c63052521c318818c2)] ?_
  decide +kernel

theorem step118835 : Forces 17 181 17 [1,3,0,15,12,0,7,14,16,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118836 : Forces 17 181 17 [1,3,0,15,12,0,7,14,0,9,10,16,0,5,6,2] [] Required := by
  refine priced 10004 [(88,p 0x10a0d6106ac83546cc4a0624e5ca31441883c718838c2),(219,p 0x10a0d6106ac835464c4a0624e54931441883c718838c2),(417,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(548,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step118837 : Forces 17 181 17 [1,3,0,15,12,0,7,14,0,9,10,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94159 : Forces 17 181 16 [1,3,0,15,12,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118833⟩, True.intro⟩, True.intro⟩, step118834⟩, True.intro⟩, True.intro⟩, step118835⟩, True.intro⟩, True.intro⟩, step118836⟩, step118837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94160 : Forces 17 181 16 [1,3,0,0,12,15,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 9996 [(427,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(171,p 0x85b318b18c517292812938d24418820c2),(86,p 0x859318b14948b1c318818c2),(684,p 0x759318b14948b1c318818c2),(85,p 0x1d318c14948b1c318818c2)] ?_
  decide +kernel

theorem step94161 : Forces 17 181 16 [1,3,0,0,12,0,7,14,15,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94162 : Forces 17 181 16 [1,3,0,0,12,0,7,14,0,9,10,15,0,5,6,2] [] Required := by
  refine priced 10008 [(199,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(100,p 0x2141ac20d5906a8c98940b49ca9262913c718838c2),(398,p 0x2141ac1cd58d6a8c96940b49c990628f2c518828c2),(646,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step94163 : Forces 17 181 16 [1,3,0,0,12,0,7,14,0,9,10,0,15,5,6,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0c58e628c96940b49ca90628f2c518828c2),(889,p 0x3263165494a078c628b1c318818c2),(889,p 0xc98c58a4a478c62891c318818c2),(222,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step75166 : Forces 17 181 15 [1,3,0,0,12,0,7,14,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94158⟩, step94159⟩, True.intro⟩, step94160⟩, True.intro⟩, True.intro⟩, step94161⟩, True.intro⟩, True.intro⟩, step94162⟩, step94163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94164 : Forces 17 181 16 [1,3,0,0,12,0,7,0,14,9,10,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step94165 : Forces 17 181 16 [1,3,15,0,12,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step118838 : Forces 17 181 17 [1,3,0,15,12,0,7,0,14,9,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118839 : Forces 17 181 17 [1,3,16,15,12,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step118840 : Forces 17 181 17 [1,3,0,15,12,16,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step118841 : Forces 17 181 17 [1,3,0,15,12,0,7,16,14,9,10,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step118842 : Forces 17 181 17 [1,3,0,15,12,0,7,0,14,9,10,16,0,5,6,2] [] Required := by
  refine priced 10002 [(268,p 0x10a0d6106ac835439a932620e5ca31441883c718838c2),(115,p 0x8506b07b5635aa2e5a0e4c831439882c518828c2),(307,p 0x42835839ab2e520e44731439882c518828c2),(728,p 0x6b5a44841c398c1c318818c2)] ?_
  decide +kernel

theorem step118843 : Forces 17 181 17 [1,3,0,15,12,0,7,0,14,9,10,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step94166 : Forces 17 181 16 [1,3,0,15,12,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118839⟩, True.intro⟩, True.intro⟩, step118840⟩, True.intro⟩, step118841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118842⟩, step118843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94167 : Forces 17 181 16 [1,3,0,0,12,15,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(333,p 0x2185062c8314398932620e2d061482913c718838c2),(334,p 0x85b318b18c515250710830d24418820c2),(1000,p 0x1d64c62c890838b1c318818c2)] ?_
  decide +kernel

theorem step94168 : Forces 17 181 16 [1,3,0,0,12,0,7,15,14,9,10,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94169 : Forces 17 181 16 [1,3,0,0,12,0,7,0,14,9,10,15,0,5,6,2] [] Required := by
  refine priced 9999 [(317,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(318,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(794,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step94170 : Forces 17 181 16 [1,3,0,0,12,0,7,0,14,9,10,0,15,5,6,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0c58e62863125cb41ca90628f2c518828c2),(889,p 0x3263164c841c78c628b1c318818c2),(889,p 0x32631644841c78c62891c318818c2),(222,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step75167 : Forces 17 181 15 [1,3,0,0,12,0,7,0,14,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94165⟩, step94166⟩, True.intro⟩, step94167⟩, True.intro⟩, step94168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94169⟩, step94170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75168 : Forces 17 181 15 [1,3,0,0,12,0,7,0,0,9,10,14,0,5,6,2] [] Required := by
  refine priced 50 [(1,p 0x42835841ab20d51b64c41cb9462913c718838c2),(2,p 0x42835841ab1cd5195cb41c990628f34518828c2),(5,p 0x6b5a55121070e630b1c318818c2)] ?_
  decide +kernel

theorem step75169 : Forces 17 181 15 [1,3,0,0,12,0,7,0,0,9,10,0,14,5,6,2] [] Required := by
  refine collision 9 11 12 14 19 ?_
  decide +kernel

theorem step58539 : Forces 17 181 14 [1,3,0,0,12,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75163⟩, step75164⟩, True.intro⟩, step75165⟩, True.intro⟩, step75166⟩, step75167⟩, True.intro⟩, True.intro⟩, step75168⟩, step75169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34905 : Forces 17 181 13 [1,3,0,0,12,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58539
  decide +kernel

theorem step34906 : Forces 17 181 13 [1,3,0,0,0,12,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34907 : Forces 17 181 13 [1,3,0,0,0,0,7,12,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34908 : Forces 17 181 13 [1,3,0,0,0,0,7,0,12,9,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(290,p 0x861418b20c50e624c9883975513c718838c2),(145,p 0x861398b1ac50c624b96839344f2c518828c2),(579,p 0x42d98c58c628a92838f3cb24418820c2),(290,p 0x1b318c10840f2c91c318818c2),(435,p 0x162108)] ?_
  decide +kernel

theorem step34909 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,9,10,12,0,5,6,2] [] Required := by
  refine priced 10008 [(105,p 0x8506b0835641aa3ac9883974d13c718838c2),(106,p 0x8506b0835641aa32c9883954d13c718838c2),(421,p 0x8506b0835639aa32b96839344f34518828c2),(315,p 0x35ad2a890838f2c91c318818c2),(211,p 0xd6b4990840d2c91c318818c2),(1053,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step34910 : Forces 17 181 13 [1,3,0,0,0,0,7,0,0,9,10,0,12,5,6,2] [] Required := by
  refine priced 10000 [(148,p 0x428316418a32c9683954cf34618830c2),(51,p 0x428316358a32b96839544f34618830c2),(100,p 0x427b16318a32b96839344f34518828c2),(244,p 0x427316318a32b94839344f34518828c2),(99,p 0x427316318a32b94839344f2c518828c2),(300,p 0x3a6316318a2ea9283913cd24418820c2),(191,p 0x19318b2a990838f34b24318818c2),(4,p 0x19318b2a990838f34b1c318818c2),(4,p 0x19318b2a890838f34b1c318818c2),(144,p 0x19318b2a890838f3491c318818c2),(78,p 0xc630990840d2c91c318818c2),(27,p 0x18c61321081a59218c6)] ?_
  decide +kernel

theorem step17437 : Forces 17 181 12 [1,3,0,0,0,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step34902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34903⟩, step34904⟩, step34905⟩, step34906⟩, True.intro⟩, step34907⟩, step34908⟩, True.intro⟩, True.intro⟩, step34909⟩, step34910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7015 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,9,10,0,0,5,6,2] [] Required := by
  refine advance 13 15 ?_ step17437
  decide +kernel

end Pure17L181
