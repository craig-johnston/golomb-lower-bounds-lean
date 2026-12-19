import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88210 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,9,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step88211 : Forces 17 181 15 [1,3,14,0,10,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step109094 : Forces 17 181 16 [1,3,0,14,10,0,8,0,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109095 : Forces 17 181 16 [1,3,15,14,10,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420318c)] ?_
  decide +kernel

theorem step109096 : Forces 17 181 16 [1,3,0,14,10,15,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(345,p 0x2185062c83146592d0716830a41442083c718838c2),(230,p 0x2185062c83146572d0714830941442083c718838c2),(345,p 0x74c630aa2420e1c318818c2),(114,p 0x6cc630aa2420e1c318818c2)] ?_
  decide +kernel

theorem step109097 : Forces 17 181 16 [1,3,0,14,10,0,8,15,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9998 [(145,p 0x2185062c831464c4a05a4e54931441883c718838c2),(435,p 0x2184d62c631464b4a0524e4c831439882c518828c2),(290,p 0x2184d62c631464b4a0524e44831439882c518828c2),(96,p 0x2184d62c63145ca4a0524e44831439882c518828c2),(48,p 0x2174c62c63145ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step109098 : Forces 17 181 16 [1,3,0,14,10,0,8,0,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step109099 : Forces 17 181 16 [1,3,0,14,10,0,8,0,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 5001 [(96,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(385,p 0x10a0d60d6accae520e44831439882c518828c2),(96,p 0x990840631818c6),(96,p 0x94a4318c)] ?_
  decide +kernel

theorem step109100 : Forces 17 181 16 [1,3,0,14,10,0,8,0,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88212 : Forces 17 181 15 [1,3,0,14,10,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109095⟩, True.intro⟩, True.intro⟩, step109096⟩, True.intro⟩, step109097⟩, step109098⟩, True.intro⟩, True.intro⟩, step109099⟩, step109100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88213 : Forces 17 181 15 [1,3,0,0,10,14,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c590628db25a0e2d061482913c718838c2),(476,p 0x759318b2a890838b1c318818c2),(477,p 0x1d318c2a890838b1c318818c2)] ?_
  decide +kernel

theorem step109101 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109102 : Forces 17 181 16 [1,3,15,0,10,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step137603 : Forces 17 181 17 [1,3,0,15,10,0,8,14,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137604 : Forces 17 181 17 [1,3,16,15,10,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step137605 : Forces 17 181 17 [1,3,0,15,10,16,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 51 [(1,p 0x861418b20c519312816938b498524a3c718838c2),(1,p 0x861418b20c519312816938a498524a3c718838c2),(2,p 0x4309ac58c628b96940a49c4a4c2c518828c2),(1,p 0x6cc63052521c318818c2)] ?_
  decide +kernel

theorem step137606 : Forces 17 181 17 [1,3,0,15,10,0,8,14,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step161610 : Forces 17 181 18 [1,3,0,15,10,0,8,14,0,9,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161611 : Forces 17 181 18 [1,3,17,15,10,0,8,14,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161612 : Forces 17 181 18 [1,3,0,15,10,17,8,14,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step161613 : Forces 17 181 18 [1,3,0,15,10,0,8,14,17,9,12,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831439882c518828c2)] ?_
  decide +kernel

theorem step161614 : Forces 17 181 18 [1,3,0,15,10,0,8,14,0,9,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137607 : Forces 17 181 17 [1,3,0,15,10,0,8,14,0,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161611⟩, True.intro⟩, True.intro⟩, step161612⟩, True.intro⟩, True.intro⟩, step161613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137608 : Forces 17 181 17 [1,3,0,15,10,0,8,14,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109103 : Forces 17 181 16 [1,3,0,15,10,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137604⟩, True.intro⟩, True.intro⟩, step137605⟩, True.intro⟩, True.intro⟩, step137606⟩, True.intro⟩, True.intro⟩, step137607⟩, step137608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109104 : Forces 17 181 16 [1,3,0,0,10,15,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(513,p 0x1d318c14948b1c318818c2),(256,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step109105 : Forces 17 181 16 [1,3,0,0,10,0,8,14,15,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step137609 : Forces 17 181 17 [1,3,0,0,10,0,8,14,0,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step137610 : Forces 17 181 17 [1,3,16,0,10,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step161615 : Forces 17 181 18 [1,3,0,16,10,0,8,14,0,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161616 : Forces 17 181 18 [1,3,17,16,10,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step161617 : Forces 17 181 18 [1,3,0,16,10,17,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161618 : Forces 17 181 18 [1,3,0,16,10,0,8,14,17,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step161619 : Forces 17 181 18 [1,3,0,16,10,0,8,14,0,9,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step137611 : Forces 17 181 17 [1,3,0,16,10,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161616⟩, True.intro⟩, True.intro⟩, step161617⟩, True.intro⟩, True.intro⟩, step161618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137612 : Forces 17 181 17 [1,3,0,0,10,16,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(244,p 0x10a0d6106ac83546cc4a0624e2d261492913c718838c2),(122,p 0x10a0d6106ac835464c4a0624e29261492913c718838c2),(122,p 0x10a0d6106ac835464c4a05a4e29261292913c618830c2),(975,p 0x39ad14948b1c318818c2)] ?_
  decide +kernel

theorem step161620 : Forces 17 181 18 [1,3,0,0,10,0,8,14,16,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step161621 : Forces 17 181 18 [1,3,17,0,10,0,8,14,16,9,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161622 : Forces 17 181 18 [1,3,0,17,10,0,8,14,16,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161623 : Forces 17 181 18 [1,3,0,0,10,17,8,14,16,9,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161624 : Forces 17 181 18 [1,3,0,0,10,0,8,14,16,9,12,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step137613 : Forces 17 181 17 [1,3,0,0,10,0,8,14,16,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161621⟩, step161622⟩, True.intro⟩, step161623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137614 : Forces 17 181 17 [1,3,0,0,10,0,8,14,0,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109106 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137610⟩, step137611⟩, True.intro⟩, step137612⟩, True.intro⟩, True.intro⟩, step137613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109107 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88214 : Forces 17 181 15 [1,3,0,0,10,0,8,14,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109102⟩, step109103⟩, True.intro⟩, step109104⟩, True.intro⟩, True.intro⟩, step109105⟩, True.intro⟩, True.intro⟩, step109106⟩, step109107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109108 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109109 : Forces 17 181 16 [1,3,15,0,10,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step137615 : Forces 17 181 17 [1,3,0,15,10,0,8,0,14,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137616 : Forces 17 181 17 [1,3,16,15,10,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step161625 : Forces 17 181 18 [1,3,0,15,10,16,8,0,14,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161626 : Forces 17 181 18 [1,3,17,15,10,16,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161627 : Forces 17 181 18 [1,3,0,15,10,16,8,17,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step173688 : Forces 17 181 19 [1,3,0,15,10,16,8,0,14,9,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173689 : Forces 17 181 19 [1,3,18,15,10,16,8,0,14,9,12,17,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173690 : Forces 17 181 19 [1,3,0,15,10,16,8,18,14,9,12,17,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step173691 : Forces 17 181 19 [1,3,0,15,10,16,8,0,14,9,12,17,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step161628 : Forces 17 181 18 [1,3,0,15,10,16,8,0,14,9,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161629 : Forces 17 181 18 [1,3,0,15,10,16,8,0,14,9,12,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137617 : Forces 17 181 17 [1,3,0,15,10,16,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161628⟩, step161629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137618 : Forces 17 181 17 [1,3,0,15,10,0,8,16,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step161630 : Forces 17 181 18 [1,3,0,15,10,0,8,0,14,9,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161631 : Forces 17 181 18 [1,3,17,15,10,0,8,0,14,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161632 : Forces 17 181 18 [1,3,0,15,10,17,8,0,14,9,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step161633 : Forces 17 181 18 [1,3,0,15,10,0,8,17,14,9,12,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step161634 : Forces 17 181 18 [1,3,0,15,10,0,8,0,14,9,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137619 : Forces 17 181 17 [1,3,0,15,10,0,8,0,14,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161631⟩, True.intro⟩, True.intro⟩, step161632⟩, True.intro⟩, step161633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137620 : Forces 17 181 17 [1,3,0,15,10,0,8,0,14,9,12,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(1905,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step109110 : Forces 17 181 16 [1,3,0,15,10,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137616⟩, True.intro⟩, True.intro⟩, step137617⟩, True.intro⟩, step137618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137619⟩, step137620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109111 : Forces 17 181 16 [1,3,0,0,10,15,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step109112 : Forces 17 181 16 [1,3,0,0,10,0,8,15,14,9,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step137621 : Forces 17 181 17 [1,3,0,0,10,0,8,0,14,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step137622 : Forces 17 181 17 [1,3,16,0,10,0,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step161635 : Forces 17 181 18 [1,3,0,16,10,0,8,0,14,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161636 : Forces 17 181 18 [1,3,17,16,10,0,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step161637 : Forces 17 181 18 [1,3,0,16,10,17,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step173692 : Forces 17 181 19 [1,3,0,16,10,0,8,17,14,9,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173693 : Forces 17 181 19 [1,3,18,16,10,0,8,17,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173694 : Forces 17 181 19 [1,3,0,16,10,18,8,17,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step173695 : Forces 17 181 19 [1,3,0,16,10,0,8,17,14,9,12,15,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161638 : Forces 17 181 18 [1,3,0,16,10,0,8,17,14,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173693⟩, True.intro⟩, True.intro⟩, step173694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161639 : Forces 17 181 18 [1,3,0,16,10,0,8,0,14,9,12,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137623 : Forces 17 181 17 [1,3,0,16,10,0,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161636⟩, True.intro⟩, True.intro⟩, step161637⟩, True.intro⟩, step161638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137624 : Forces 17 181 17 [1,3,0,0,10,16,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(1250,p 0xe6b4890838b1c318818c2)] ?_
  decide +kernel

theorem step161640 : Forces 17 181 18 [1,3,0,0,10,0,8,16,14,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step161641 : Forces 17 181 18 [1,3,17,0,10,0,8,16,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161642 : Forces 17 181 18 [1,3,0,17,10,0,8,16,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161643 : Forces 17 181 18 [1,3,0,0,10,17,8,16,14,9,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161644 : Forces 17 181 18 [1,3,0,0,10,0,8,16,14,9,12,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step137625 : Forces 17 181 17 [1,3,0,0,10,0,8,16,14,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161641⟩, step161642⟩, True.intro⟩, step161643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137626 : Forces 17 181 17 [1,3,0,0,10,0,8,0,14,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109113 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137622⟩, step137623⟩, True.intro⟩, step137624⟩, True.intro⟩, step137625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109114 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88215 : Forces 17 181 15 [1,3,0,0,10,0,8,0,14,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109109⟩, step109110⟩, True.intro⟩, step109111⟩, True.intro⟩, step109112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109113⟩, step109114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109115 : Forces 17 181 16 [1,3,0,0,10,0,8,0,0,9,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step109116 : Forces 17 181 16 [1,3,15,0,10,0,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step109117 : Forces 17 181 16 [1,3,0,15,10,0,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 5001 [(96,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(385,p 0x10a0d60d6accae520e44831439882c518828c2),(96,p 0x990840631818c6),(96,p 0x94a4318c)] ?_
  decide +kernel

theorem step109118 : Forces 17 181 16 [1,3,0,0,10,15,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 10007 [(185,p 0x2141ac20d5906a8db2620e2d061482913c718838c2),(371,p 0x2141ac20d5906a8db25a0e29061282913c718838c2),(555,p 0x35ad2a89083891c318818c2)] ?_
  decide +kernel

theorem step137627 : Forces 17 181 17 [1,3,0,0,10,0,8,15,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step137628 : Forces 17 181 17 [1,3,16,0,10,0,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step137629 : Forces 17 181 17 [1,3,0,16,10,0,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137630 : Forces 17 181 17 [1,3,0,0,10,16,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step161645 : Forces 17 181 18 [1,3,0,0,10,0,8,15,16,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step161646 : Forces 17 181 18 [1,3,17,0,10,0,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step173696 : Forces 17 181 19 [1,3,0,17,10,0,8,15,16,9,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173697 : Forces 17 181 19 [1,3,18,17,10,0,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 35 ?_
  decide +kernel

theorem step173698 : Forces 17 181 19 [1,3,0,17,10,18,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step173699 : Forces 17 181 19 [1,3,0,17,10,0,8,15,16,9,12,14,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161647 : Forces 17 181 18 [1,3,0,17,10,0,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173697⟩, True.intro⟩, True.intro⟩, step173698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161648 : Forces 17 181 18 [1,3,0,0,10,17,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step161649 : Forces 17 181 18 [1,3,0,0,10,0,8,15,16,9,12,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137631 : Forces 17 181 17 [1,3,0,0,10,0,8,15,16,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161646⟩, step161647⟩, True.intro⟩, step161648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137632 : Forces 17 181 17 [1,3,0,0,10,0,8,15,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49ca92628f34618830c2),(4,p 0xc96940b49ca90628f34618830c2),(12,p 0xc96940a49c990628f34518828c2),(8,p 0xb94940949c88e628b24418820c2),(4,p 0xa4a478c62891c318818c2),(2,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step109119 : Forces 17 181 16 [1,3,0,0,10,0,8,15,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137628⟩, step137629⟩, True.intro⟩, step137630⟩, True.intro⟩, True.intro⟩, step137631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137633 : Forces 17 181 17 [1,3,0,0,10,0,8,0,15,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step137634 : Forces 17 181 17 [1,3,16,0,10,0,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x8506b0835635aa2e520e4c831478a41852082902),(666,p 0x39ad22420e3c63142908),(2000,p 0x1084063182108)] ?_
  decide +kernel

theorem step137635 : Forces 17 181 17 [1,3,0,16,10,0,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137636 : Forces 17 181 17 [1,3,0,0,10,16,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step137637 : Forces 17 181 17 [1,3,0,0,10,0,8,16,15,9,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step137638 : Forces 17 181 17 [1,3,0,0,10,0,8,0,15,9,12,14,16,6,5,2] [] Required := by
  refine collision 8 11 11 14 36 ?_
  decide +kernel

theorem step109120 : Forces 17 181 16 [1,3,0,0,10,0,8,0,15,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137634⟩, step137635⟩, True.intro⟩, step137636⟩, True.intro⟩, step137637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109121 : Forces 17 181 16 [1,3,0,0,10,0,8,0,0,9,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88216 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109116⟩, step109117⟩, True.intro⟩, step109118⟩, True.intro⟩, step109119⟩, step109120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88217 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,9,12,0,14,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x21418b1cc5195cb41c990628f2c518828c2),(1250,p 0xc98c5954c841c78c628b1c318818c2),(833,p 0xc98c59544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71405 : Forces 17 181 14 [1,3,0,0,10,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88211⟩, step88212⟩, True.intro⟩, step88213⟩, True.intro⟩, step88214⟩, step88215⟩, True.intro⟩, True.intro⟩, step88216⟩, step88217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52691 : Forces 17 181 13 [1,3,0,0,10,0,8,0,0,9,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71405
  decide +kernel

theorem step88218 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,9,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step88219 : Forces 17 181 15 [1,3,14,0,10,0,8,0,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step88220 : Forces 17 181 15 [1,3,0,14,10,0,8,0,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8cae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step109122 : Forces 17 181 16 [1,3,0,0,10,14,8,0,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step109123 : Forces 17 181 16 [1,3,15,0,10,14,8,0,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step109124 : Forces 17 181 16 [1,3,0,15,10,14,8,0,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step137639 : Forces 17 181 17 [1,3,0,0,10,14,8,15,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step137640 : Forces 17 181 17 [1,3,16,0,10,14,8,15,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step137641 : Forces 17 181 17 [1,3,0,16,10,14,8,15,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(2,p 0x42835864c5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step161650 : Forces 17 181 18 [1,3,0,0,10,14,8,15,16,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step161651 : Forces 17 181 18 [1,3,17,0,10,14,8,15,16,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step161652 : Forces 17 181 18 [1,3,0,17,10,14,8,15,16,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step173700 : Forces 17 181 19 [1,3,0,0,10,14,8,15,16,9,17,12,0,6,5,2] [18] Required := by
  refine priced 282 [(8,p 0x42835841ab1ad50f34618830c2),(12,p 0x42835839ab1ad50f34518828c2),(8,p 0x109ad60b24418820c2),(6,p 0x1ad6891c318818c2)] ?_
  decide +kernel

theorem step173701 : Forces 17 181 19 [1,3,18,0,10,14,8,15,16,9,17,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step173702 : Forces 17 181 19 [1,3,0,18,10,14,8,15,16,9,17,12,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 42 ?_
  decide +kernel

theorem step173703 : Forces 17 181 19 [1,3,0,0,10,14,8,15,16,9,17,12,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161653 : Forces 17 181 18 [1,3,0,0,10,14,8,15,16,9,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173701⟩, step173702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161654 : Forces 17 181 18 [1,3,0,0,10,14,8,15,16,9,0,12,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137642 : Forces 17 181 17 [1,3,0,0,10,14,8,15,16,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161651⟩, step161652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161653⟩, True.intro⟩, step161654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137643 : Forces 17 181 17 [1,3,0,0,10,14,8,15,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step137644 : Forces 17 181 17 [1,3,0,0,10,14,8,15,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109125 : Forces 17 181 16 [1,3,0,0,10,14,8,15,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137640⟩, step137641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137642⟩, True.intro⟩, step137643⟩, True.intro⟩, step137644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109126 : Forces 17 181 16 [1,3,0,0,10,14,8,0,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step109127 : Forces 17 181 16 [1,3,0,0,10,14,8,0,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step109128 : Forces 17 181 16 [1,3,0,0,10,14,8,0,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290612828f34618830c2),(4,p 0x84d5a8cae5a0e290610828f34618830c2),(12,p 0x74d5a8cae520e250610828f34518828c2),(8,p 0x3262d45d5250710830b24418820c2),(4,p 0x192d6a2a89083891c318818c2),(2,p 0xb5ac99084091c318818c2)] ?_
  decide +kernel

theorem step88221 : Forces 17 181 15 [1,3,0,0,10,14,8,0,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109123⟩, step109124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109125⟩, step109126⟩, True.intro⟩, step109127⟩, True.intro⟩, step109128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109129 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step109130 : Forces 17 181 16 [1,3,15,0,10,0,8,14,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step109131 : Forces 17 181 16 [1,3,0,15,10,0,8,14,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d45ca4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step137645 : Forces 17 181 17 [1,3,0,0,10,15,8,14,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step137646 : Forces 17 181 17 [1,3,16,0,10,15,8,14,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step137647 : Forces 17 181 17 [1,3,0,16,10,15,8,14,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(2,p 0x42835864c5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step137648 : Forces 17 181 17 [1,3,0,0,10,15,8,14,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step137649 : Forces 17 181 17 [1,3,0,0,10,15,8,14,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step137650 : Forces 17 181 17 [1,3,0,0,10,15,8,14,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109132 : Forces 17 181 16 [1,3,0,0,10,15,8,14,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137646⟩, step137647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137648⟩, True.intro⟩, step137649⟩, True.intro⟩, step137650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109133 : Forces 17 181 16 [1,3,0,0,10,0,8,14,15,9,0,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a0990628f2c518828c2),(1,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step137651 : Forces 17 181 17 [1,3,0,0,10,0,8,14,0,9,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step161655 : Forces 17 181 18 [1,3,16,0,10,0,8,14,0,9,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x426b585ca4a04a4e44731458841842082102),(4,p 0xd6b452523c63142108),(2,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step161656 : Forces 17 181 18 [1,3,16,17,10,0,8,14,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161657 : Forces 17 181 18 [1,3,16,0,10,17,8,14,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step173704 : Forces 17 181 19 [1,3,16,0,10,0,8,14,17,9,15,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step173705 : Forces 17 181 19 [1,3,16,18,10,0,8,14,17,9,15,12,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 48 ?_
  decide +kernel

theorem step173706 : Forces 17 181 19 [1,3,16,0,10,18,8,14,17,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step173707 : Forces 17 181 19 [1,3,16,0,10,0,8,14,17,9,15,12,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161658 : Forces 17 181 18 [1,3,16,0,10,0,8,14,17,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173705⟩, True.intro⟩, step173706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161659 : Forces 17 181 18 [1,3,16,0,10,0,8,14,0,9,15,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e54931478c41862083102),(4,p 0x64b4a05a4e54831478c41862083102),(12,p 0x64b4a0524e4c831478c41852082902),(8,p 0x5ca4a04a4e44731458841842082102),(4,p 0x52523c63142108),(2,p 0x1294863182108)] ?_
  decide +kernel

theorem step137652 : Forces 17 181 17 [1,3,16,0,10,0,8,14,0,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161656⟩, True.intro⟩, step161657⟩, True.intro⟩, True.intro⟩, step161658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137653 : Forces 17 181 17 [1,3,0,16,10,0,8,14,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(370,p 0x8506b06b565ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step137654 : Forces 17 181 17 [1,3,0,0,10,16,8,14,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step137655 : Forces 17 181 17 [1,3,0,0,10,0,8,14,16,9,15,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6ac990628f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step137656 : Forces 17 181 17 [1,3,0,0,10,0,8,14,0,9,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109134 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137652⟩, step137653⟩, True.intro⟩, step137654⟩, True.intro⟩, True.intro⟩, step137655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109135 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step88222 : Forces 17 181 15 [1,3,0,0,10,0,8,14,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109130⟩, step109131⟩, True.intro⟩, step109132⟩, True.intro⟩, True.intro⟩, step109133⟩, True.intro⟩, step109134⟩, True.intro⟩, step109135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109136 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step109137 : Forces 17 181 16 [1,3,15,0,10,0,8,0,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step109138 : Forces 17 181 16 [1,3,0,15,10,0,8,0,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(212,p 0x2141ac3662d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step109139 : Forces 17 181 16 [1,3,0,0,10,15,8,0,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step109140 : Forces 17 181 16 [1,3,0,0,10,0,8,15,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step137657 : Forces 17 181 17 [1,3,0,0,10,0,8,0,14,9,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step161660 : Forces 17 181 18 [1,3,16,0,10,0,8,0,14,9,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step161661 : Forces 17 181 18 [1,3,16,17,10,0,8,0,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161662 : Forces 17 181 18 [1,3,16,0,10,17,8,0,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step173708 : Forces 17 181 19 [1,3,16,0,10,0,8,17,14,9,15,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step173709 : Forces 17 181 19 [1,3,16,18,10,0,8,17,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 38 ?_
  decide +kernel

theorem step173710 : Forces 17 181 19 [1,3,16,0,10,18,8,17,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step173711 : Forces 17 181 19 [1,3,16,0,10,0,8,17,14,9,15,12,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161663 : Forces 17 181 18 [1,3,16,0,10,0,8,17,14,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173709⟩, True.intro⟩, step173710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161664 : Forces 17 181 18 [1,3,16,0,10,0,8,0,14,9,15,12,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137658 : Forces 17 181 17 [1,3,16,0,10,0,8,0,14,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161661⟩, True.intro⟩, step161662⟩, True.intro⟩, step161663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137659 : Forces 17 181 17 [1,3,0,16,10,0,8,0,14,9,15,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x42835835ab2e520e4c831439882c518828c2),(370,p 0x42835835ab2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step137660 : Forces 17 181 17 [1,3,0,0,10,16,8,0,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step137661 : Forces 17 181 17 [1,3,0,0,10,0,8,16,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step137662 : Forces 17 181 17 [1,3,0,0,10,0,8,0,14,9,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109141 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137658⟩, step137659⟩, True.intro⟩, step137660⟩, True.intro⟩, step137661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109142 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step88223 : Forces 17 181 15 [1,3,0,0,10,0,8,0,14,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109137⟩, step109138⟩, True.intro⟩, step109139⟩, True.intro⟩, step109140⟩, True.intro⟩, True.intro⟩, step109141⟩, True.intro⟩, step109142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109143 : Forces 17 181 16 [1,3,0,0,10,0,8,0,0,9,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step109144 : Forces 17 181 16 [1,3,15,0,10,0,8,0,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step109145 : Forces 17 181 16 [1,3,0,15,10,0,8,0,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 5001 [(96,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(385,p 0x10a0d60d6accae520e44831439882c518828c2),(96,p 0x990840631818c6),(96,p 0x94a4318c)] ?_
  decide +kernel

theorem step109146 : Forces 17 181 16 [1,3,0,0,10,15,8,0,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109147 : Forces 17 181 16 [1,3,0,0,10,0,8,15,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step137663 : Forces 17 181 17 [1,3,0,0,10,0,8,0,15,9,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step161665 : Forces 17 181 18 [1,3,16,0,10,0,8,0,15,9,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step161666 : Forces 17 181 18 [1,3,16,17,10,0,8,0,15,9,14,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2a520e4483143988),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step161667 : Forces 17 181 18 [1,3,16,0,10,17,8,0,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step173712 : Forces 17 181 19 [1,3,16,0,10,0,8,17,15,9,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step173713 : Forces 17 181 19 [1,3,16,18,10,0,8,17,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 38 ?_
  decide +kernel

theorem step173714 : Forces 17 181 19 [1,3,16,0,10,18,8,17,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step173715 : Forces 17 181 19 [1,3,16,0,10,0,8,17,15,9,14,12,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step161668 : Forces 17 181 18 [1,3,16,0,10,0,8,17,15,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173713⟩, True.intro⟩, step173714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161669 : Forces 17 181 18 [1,3,16,0,10,0,8,0,15,9,14,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step137664 : Forces 17 181 17 [1,3,16,0,10,0,8,0,15,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161666⟩, True.intro⟩, step161667⟩, True.intro⟩, step161668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137665 : Forces 17 181 17 [1,3,0,16,10,0,8,0,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137666 : Forces 17 181 17 [1,3,0,0,10,16,8,0,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step137667 : Forces 17 181 17 [1,3,0,0,10,0,8,16,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step137668 : Forces 17 181 17 [1,3,0,0,10,0,8,0,15,9,14,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step109148 : Forces 17 181 16 [1,3,0,0,10,0,8,0,15,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137664⟩, step137665⟩, True.intro⟩, step137666⟩, True.intro⟩, step137667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109149 : Forces 17 181 16 [1,3,0,0,10,0,8,0,0,9,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88224 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109144⟩, step109145⟩, True.intro⟩, step109146⟩, True.intro⟩, step109147⟩, step109148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88225 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,9,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71406 : Forces 17 181 14 [1,3,0,0,10,0,8,0,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88219⟩, step88220⟩, True.intro⟩, step88221⟩, True.intro⟩, step88222⟩, step88223⟩, True.intro⟩, step88224⟩, True.intro⟩, step88225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52692 : Forces 17 181 13 [1,3,0,0,10,0,8,0,0,9,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71406
  decide +kernel

theorem step52693 : Forces 17 181 13 [1,3,0,0,10,0,8,0,0,9,0,0,12,6,5,2] [] Required := by
  refine priced 9999 [(842,p 0x42e9ab5195ca41c990628f34518828c2),(211,p 0x32c96b5154c841c78e628b1c318818c2),(210,p 0x32b96b51544841c78c62891c318818c2),(105,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
