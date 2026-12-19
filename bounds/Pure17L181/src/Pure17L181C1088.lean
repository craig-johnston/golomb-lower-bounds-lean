import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53531 : Forces 17 181 13 [1,3,0,0,9,0,0,10,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931282ea92628f34618830c2),(4,p 0x10c283166d92d282ea90628f34618830c2),(12,p 0x10c273166d92d282a990628f34518828c2),(8,p 0x10b6631665729282688e628b24418820c2),(4,p 0x36c98c59729292278c62891c318818c2),(2,p 0x3663185494a478c63091c318818c2)] ?_
  decide +kernel

theorem step53532 : Forces 17 181 13 [1,3,12,0,9,0,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a523c63182108)] ?_
  decide +kernel

theorem step53533 : Forces 17 181 13 [1,3,0,12,9,0,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(72,p 0x861418b36c989417549314418834618830c2),(363,p 0x861418b36c9894174c8314418834618830c2),(72,p 0x861418b36c9694174c8314418834618830c2),(218,p 0x861398b32b9694154c831439882c518828c2),(72,p 0x85d358b32b96941344731431882c518828c2),(145,p 0x85b318b32b94941344731431882c518828c2),(290,p 0x5494a439ce),(217,p 0x2a4a52),(290,p 0x5294)] ?_
  decide +kernel

theorem step53534 : Forces 17 181 13 [1,3,0,0,9,12,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 9995 [(271,p 0x861418b3ac98941728e612729134618830c2),(317,p 0x861418b36c98941728e612729134618830c2),(45,p 0x861418b32c96941524e610728f34618830c2),(227,p 0x42c98c5975494a088e730b24318818c2),(135,p 0x3a63185d325281073891c318818c2),(362,p 0xd98c61725290e73891c318818c2)] ?_
  decide +kernel

theorem step90234 : Forces 17 181 15 [1,3,0,0,9,0,12,10,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step90235 : Forces 17 181 15 [1,3,14,0,9,0,12,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a9294863182108)] ?_
  decide +kernel

theorem step90236 : Forces 17 181 15 [1,3,0,14,9,0,12,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc59964b4a0524e4c8314398834518828c2)] ?_
  decide +kernel

theorem step90237 : Forces 17 181 15 [1,3,0,0,9,14,12,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(370,p 0x430a0c59b64c4a05a4e292612928f34618830c2),(371,p 0x2184e62ccae5a50292712930f2c518828c2),(740,p 0x759318b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step90238 : Forces 17 181 15 [1,3,0,0,9,0,12,10,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step90239 : Forces 17 181 15 [1,3,0,0,9,0,12,10,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step90240 : Forces 17 181 15 [1,3,0,0,9,0,12,10,0,0,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step90241 : Forces 17 181 15 [1,3,0,0,9,0,12,10,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x21398b32b96940a49c990628f2c518828c2),(477,p 0x3263165ca4a478c62891c318818c2)] ?_
  decide +kernel

theorem step71658 : Forces 17 181 14 [1,3,0,0,9,0,12,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90235⟩, step90236⟩, True.intro⟩, step90237⟩, True.intro⟩, True.intro⟩, step90238⟩, step90239⟩, True.intro⟩, step90240⟩, step90241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53535 : Forces 17 181 13 [1,3,0,0,9,0,12,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71658
  decide +kernel

theorem step53536 : Forces 17 181 13 [1,3,0,0,9,0,0,10,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x861418b36629231482ea92628f34618830c2),(111,p 0x861418b3262922d482e992628f34618830c2),(333,p 0x861398b3262922d482a990628f2c518828c2),(56,p 0x859318b2e5a9229482678c628b24418820c2),(166,p 0x3ec98c59729492278c628b1c318818c2),(500,p 0x3ac98c59729492268c628b1c318818c2)] ?_
  decide +kernel

theorem step90242 : Forces 17 181 15 [1,3,0,0,9,0,0,10,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step90243 : Forces 17 181 15 [1,3,14,0,9,0,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a523c63182108)] ?_
  decide +kernel

theorem step90244 : Forces 17 181 15 [1,3,0,14,9,0,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(296,p 0x430a0c58e628c989417549314418834618830c2),(148,p 0x430a0c58e628c989417548314418834618830c2),(75,p 0x4309ac58c628c96941544831439882c518828c2),(74,p 0x4309ac58c628b96941544831439882c518828c2),(74,p 0x4309ac58c628b96941544831431882c518828c2),(296,p 0x42e98c58c628b96941344731431882c518828c2)] ?_
  decide +kernel

theorem step90245 : Forces 17 181 15 [1,3,0,0,9,14,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9998 [(244,p 0x430a0c58e628c98941728e612729134618830c2),(325,p 0x430a0c58d628c96941724e610728f34618830c2),(81,p 0x42e9ac58c628b96941320e610728d2c518828c2),(82,p 0x10b263165494a088e730b1c318818c2),(731,p 0xeb263165494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113378 : Forces 17 181 16 [1,3,0,0,9,0,14,10,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step113379 : Forces 17 181 16 [1,3,15,0,9,0,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step113380 : Forces 17 181 16 [1,3,0,15,9,0,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step113381 : Forces 17 181 16 [1,3,0,0,9,15,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step113382 : Forces 17 181 16 [1,3,0,0,9,0,14,10,15,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(423,p 0x10c28316398a18c48c620a92629134618830c2),(53,p 0x861418b1ac50c624990628f2c518828c2),(212,p 0x2164c62c78c628b1c318818c2),(1270,p 0x1d64c62c68c628b1c318818c2)] ?_
  decide +kernel

theorem step113383 : Forces 17 181 16 [1,3,0,0,9,0,14,10,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x2141ac20d58f6a8c98940b49c992629134618830c2),(555,p 0x735a5494a068c628b1c318818c2),(556,p 0x1ad69325280c630b1c318818c2)] ?_
  decide +kernel

theorem step113384 : Forces 17 181 16 [1,3,0,0,9,0,14,10,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90246 : Forces 17 181 15 [1,3,0,0,9,0,14,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113379⟩, step113380⟩, True.intro⟩, step113381⟩, True.intro⟩, True.intro⟩, step113382⟩, True.intro⟩, True.intro⟩, step113383⟩, step113384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90247 : Forces 17 181 15 [1,3,0,0,9,0,0,10,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(78,p 0x430a0c5906286b1231882ea92629134618830c2),(387,p 0x430a0c58e628631231882ea92629134618830c2),(233,p 0x859318b2278c628b24318818c2),(1162,p 0x759318b2268c628b1c318818c2),(466,p 0x739c2108)] ?_
  decide +kernel

theorem step90248 : Forces 17 181 15 [1,3,0,0,9,0,0,10,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab20d51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step90249 : Forces 17 181 15 [1,3,0,0,9,0,0,10,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71659 : Forces 17 181 14 [1,3,0,0,9,0,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90243⟩, step90244⟩, True.intro⟩, step90245⟩, step90246⟩, True.intro⟩, step90247⟩, True.intro⟩, True.intro⟩, step90248⟩, step90249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53537 : Forces 17 181 13 [1,3,0,0,9,0,0,10,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71659
  decide +kernel

theorem step53538 : Forces 17 181 13 [1,3,0,0,9,0,0,10,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 9999 [(207,p 0x8506b0835675931282ea92629134618830c2),(207,p 0x8506b083566d931282ea92628f34618830c2),(207,p 0x8506b083566d931282e990628f34618830c2),(42,p 0x8506b083566d931282e990628f2c518828c2),(82,p 0x8506b07b566592d282a890628f2c518828c2),(207,p 0x6b5a5c94a488c63091c318818c2),(62,p 0x6b5a5494a478c63091c318818c2),(208,p 0x5494a478c63091c318818c2)] ?_
  decide +kernel

theorem step53539 : Forces 17 181 13 [1,3,0,0,9,0,0,10,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10004 [(435,p 0x4283166d92d282e990628f34518828c2),(435,p 0x4273166572d282a890628d2c518828c2),(434,p 0x63185d525282268c628b1c318818c2),(435,p 0xa92948f18c61218c6)] ?_
  decide +kernel

theorem step28827 : Forces 17 181 12 [1,3,0,0,9,0,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53532⟩, step53533⟩, True.intro⟩, step53534⟩, step53535⟩, True.intro⟩, step53536⟩, step53537⟩, True.intro⟩, step53538⟩, step53539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12008 : Forces 17 181 11 [1,3,0,0,9,0,0,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28827
  decide +kernel

theorem step53540 : Forces 17 181 13 [1,3,0,0,9,0,0,0,10,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524caea92628f34618830c2),(4,p 0x10c283166cc524baea90628f34618830c2),(12,p 0x10c273166cc524baa990628f34518828c2),(8,p 0x10b6631664b524aa688e628b24418820c2),(4,p 0xdb263165ca5248a278c62891c318818c2),(2,p 0x366318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step53541 : Forces 17 181 13 [1,3,12,0,9,0,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5113c63182108)] ?_
  decide +kernel

theorem step53542 : Forces 17 181 13 [1,3,0,12,9,0,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(169,p 0x861418b366292657549314398834618830c2),(339,p 0x861398b3262925d54c8314398834518828c2),(339,p 0x861398b3262925d54c731439882c518828c2),(170,p 0x85d318b325a925d344731431882c518828c2),(339,p 0x294a1e318c),(169,p 0xa528318c)] ?_
  decide +kernel

theorem step53543 : Forces 17 181 13 [1,3,0,0,9,12,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x861418b3662925d728e612728f34618830c2),(666,p 0x3ac98c59729492678e730b1c318818c2)] ?_
  decide +kernel

theorem step90250 : Forces 17 181 15 [1,3,0,0,9,0,12,0,10,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90251 : Forces 17 181 15 [1,3,14,0,9,0,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step90252 : Forces 17 181 15 [1,3,0,14,9,0,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc59931492e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step90253 : Forces 17 181 15 [1,3,0,0,9,14,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b31492e5a0e250612828f34618830c2),(666,p 0xeb263165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step90254 : Forces 17 181 15 [1,3,0,0,9,0,12,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step113385 : Forces 17 181 16 [1,3,0,0,9,0,12,0,10,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step113386 : Forces 17 181 16 [1,3,15,0,9,0,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step113387 : Forces 17 181 16 [1,3,0,15,9,0,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step113388 : Forces 17 181 16 [1,3,0,0,9,15,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step113389 : Forces 17 181 16 [1,3,0,0,9,0,12,15,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step143687 : Forces 17 181 17 [1,3,0,0,9,0,12,0,10,14,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step143688 : Forces 17 181 17 [1,3,16,0,9,0,12,0,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step143689 : Forces 17 181 17 [1,3,0,16,9,0,12,0,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 9997 [(408,p 0x8506b0835635aa325a0e4c9314398834618830c2),(204,p 0x8506b0835635aa2e5a0e4c8314398834618830c2),(204,p 0x42835839ab2e520e44731439882c518828c2),(817,p 0x10840631818c6)] ?_
  decide +kernel

theorem step143690 : Forces 17 181 17 [1,3,0,0,9,16,12,0,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step143691 : Forces 17 181 17 [1,3,0,0,9,0,12,16,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8990628f34518828c2),(715,p 0xd6b478c628b1c318818c2),(714,p 0x18c61218c6)] ?_
  decide +kernel

theorem step143692 : Forces 17 181 17 [1,3,0,0,9,0,12,0,10,14,8,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113390 : Forces 17 181 16 [1,3,0,0,9,0,12,0,10,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143688⟩, step143689⟩, True.intro⟩, step143690⟩, True.intro⟩, step143691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113391 : Forces 17 181 16 [1,3,0,0,9,0,12,0,10,14,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x109cc58d62863125cb41c990628f34518828c2),(595,p 0x109cc58d62863125ca41c990628f34518828c2),(119,p 0x109cc58d62863125ca41c990628f2c518828c2),(238,p 0x3263164c841c78c628b1c318818c2),(119,p 0x63184c841c78c628b1c318818c2),(239,p 0x631844841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90255 : Forces 17 181 15 [1,3,0,0,9,0,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113386⟩, step113387⟩, True.intro⟩, step113388⟩, True.intro⟩, step113389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113390⟩, step113391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90256 : Forces 17 181 15 [1,3,0,0,9,0,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 10005 [(145,p 0x42835841ab3a629264b41ca92628f34618830c2),(435,p 0x42835841ab3a629264b41c992628f34618830c2),(145,p 0x42835841ab36629264b41c992628f34618830c2),(434,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90257 : Forces 17 181 15 [1,3,0,0,9,0,12,0,10,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(69,p 0x21418b3662925cb41c992628f34618830c2),(278,p 0x21418b3262925cb41c992628f34618830c2),(70,p 0x21418b3262925ca41c990628f2c518828c2),(139,p 0x21398b325a925ca41c990628f2c518828c2),(69,p 0x21398b325a925ca41c88e628d2c518828c2),(69,p 0x1b318b2e5a924c941c78e628b24418820c2),(903,p 0x1b318b2e5a924c841c78c628b1c318818c2),(70,p 0x19318b2e5a924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71660 : Forces 17 181 14 [1,3,0,0,9,0,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90251⟩, step90252⟩, True.intro⟩, step90253⟩, True.intro⟩, step90254⟩, True.intro⟩, step90255⟩, True.intro⟩, step90256⟩, step90257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53544 : Forces 17 181 13 [1,3,0,0,9,0,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71660
  decide +kernel

theorem step53545 : Forces 17 181 13 [1,3,0,0,9,0,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x861418b36629231482ea92628f34618830c2),(111,p 0x861418b3262922d482e992628f34618830c2),(333,p 0x861398b3262922d482a990628f2c518828c2),(56,p 0x859318b2e5a9229482678c628b24418820c2),(166,p 0x3ec98c59729492278c628b1c318818c2),(500,p 0x3ac98c59729492268c628b1c318818c2)] ?_
  decide +kernel

theorem step90258 : Forces 17 181 15 [1,3,0,0,9,0,0,0,10,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624caea92628f34618830c2),(4,p 0x861418b1ac50c624baea90628f34618830c2),(12,p 0x861398b1ac50c624baa990628f34518828c2),(8,p 0x42d98c58c628aa688e628b24418820c2),(4,p 0x1b64c62c8a278c62891c318818c2),(2,p 0x1b318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step90259 : Forces 17 181 15 [1,3,14,0,9,0,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6113c63182108)] ?_
  decide +kernel

theorem step113392 : Forces 17 181 16 [1,3,0,14,9,0,0,0,10,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312657549314398834618830c2),(4,p 0x430a0c58d62863125d7548314398834618830c2),(12,p 0x4309cc58d62863125d54c8314398834518828c2),(8,p 0x10b66316318a2a9a2398a24418820c2),(4,p 0x6d9318b2289e318a1c318818c2),(2,p 0x6cc63089e318c1c318818c2)] ?_
  decide +kernel

theorem step113393 : Forces 17 181 16 [1,3,15,14,9,0,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x2185062c6b14318932baa498a1cc40c61863083182),(137,p 0x2185062c6b1431892ebaa418a1cc40c61863083182),(409,p 0x861398b1ac50c624baa99062873103186),(273,p 0x10b66316318a2a9a2398a),(136,p 0x6d9318b2289e318a),(454,p 0x6cc63089e318c)] ?_
  decide +kernel

theorem step113394 : Forces 17 181 16 [1,3,0,14,9,15,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2185062c6b1431892eb92730839439c834618830c2),(370,p 0x1b318c2239ce1c318818c2),(1482,p 0x2239ce)] ?_
  decide +kernel

theorem step143693 : Forces 17 181 17 [1,3,0,14,9,0,15,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143694 : Forces 17 181 17 [1,3,16,14,9,0,15,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166494 : Forces 17 181 18 [1,3,0,14,9,16,15,0,10,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166495 : Forces 17 181 18 [1,3,17,14,9,16,15,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166496 : Forces 17 181 18 [1,3,0,14,9,16,15,17,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step166497 : Forces 17 181 18 [1,3,0,14,9,16,15,0,10,12,8,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step166498 : Forces 17 181 18 [1,3,0,14,9,16,15,0,10,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step143695 : Forces 17 181 17 [1,3,0,14,9,16,15,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166497⟩, step166498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166499 : Forces 17 181 18 [1,3,0,14,9,0,15,16,10,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166500 : Forces 17 181 18 [1,3,17,14,9,0,15,16,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166501 : Forces 17 181 18 [1,3,0,14,9,17,15,16,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step166502 : Forces 17 181 18 [1,3,0,14,9,0,15,16,10,12,8,17,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644731439882c518828c2)] ?_
  decide +kernel

theorem step166503 : Forces 17 181 18 [1,3,0,14,9,0,15,16,10,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step143696 : Forces 17 181 17 [1,3,0,14,9,0,15,16,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166500⟩, True.intro⟩, True.intro⟩, step166501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166502⟩, step166503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143697 : Forces 17 181 17 [1,3,0,14,9,0,15,0,10,12,8,16,0,6,5,2] [] Required := by
  refine priced 9997 [(408,p 0x8506b0835635aa325a0e4c9314398834618830c2),(204,p 0x8506b0835635aa2e5a0e4c8314398834618830c2),(204,p 0x42835839ab2e520e44731439882c518828c2),(817,p 0x10840631818c6)] ?_
  decide +kernel

theorem step143698 : Forces 17 181 17 [1,3,0,14,9,0,15,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113395 : Forces 17 181 16 [1,3,0,14,9,0,15,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143694⟩, True.intro⟩, True.intro⟩, step143695⟩, True.intro⟩, step143696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143697⟩, step143698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113396 : Forces 17 181 16 [1,3,0,14,9,0,0,15,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 40 [(2,p 0x2185062c7314318918c4174c9314398834618830c2),(1,p 0x2164c62c89e318a24318818c2),(4,p 0x1d64c62c79a318a1c318818c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step113397 : Forces 17 181 16 [1,3,0,14,9,0,0,0,10,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step113398 : Forces 17 181 16 [1,3,0,14,9,0,0,0,10,12,8,0,15,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x109cc58d62863125d54c8314398834518828c2),(1,p 0x19318b2289e318a1c318818c2)] ?_
  decide +kernel

theorem step90260 : Forces 17 181 15 [1,3,0,14,9,0,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113393⟩, True.intro⟩, True.intro⟩, step113394⟩, step113395⟩, step113396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113397⟩, step113398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90261 : Forces 17 181 15 [1,3,0,0,9,14,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(482,p 0x430a0c58d628631265728e612728f34618830c2),(120,p 0x430a0c58d62863125d724e610728f34618830c2),(241,p 0x859318b2688e730b24318818c2),(603,p 0x759318b2678e730b1c318818c2),(241,p 0x739c2108)] ?_
  decide +kernel

theorem step113399 : Forces 17 181 16 [1,3,0,0,9,0,14,0,10,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step113400 : Forces 17 181 16 [1,3,15,0,9,0,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step143699 : Forces 17 181 17 [1,3,0,15,9,0,14,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143700 : Forces 17 181 17 [1,3,16,15,9,0,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143701 : Forces 17 181 17 [1,3,0,15,9,16,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 11 30 ?_
  decide +kernel

theorem step143702 : Forces 17 181 17 [1,3,0,15,9,0,14,16,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 30 ?_
  decide +kernel

theorem step143703 : Forces 17 181 17 [1,3,0,15,9,0,14,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step143704 : Forces 17 181 17 [1,3,0,15,9,0,14,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113401 : Forces 17 181 16 [1,3,0,15,9,0,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143700⟩, True.intro⟩, True.intro⟩, step143701⟩, True.intro⟩, step143702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143703⟩, step143704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113402 : Forces 17 181 16 [1,3,0,0,9,15,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 40 [(2,p 0x2185062c73143189325a0e290612828f34618830c2),(1,p 0x2164c62c990838b24318818c2),(1,p 0x1d64c62c990838b1c318818c2),(3,p 0x759318b12840b1c318818c2)] ?_
  decide +kernel

theorem step113403 : Forces 17 181 16 [1,3,0,0,9,0,14,15,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(423,p 0x10c28316398a18c48c620a92629134618830c2),(53,p 0x861418b1ac50c624990628f2c518828c2),(212,p 0x2164c62c78c628b1c318818c2),(1270,p 0x1d64c62c68c628b1c318818c2)] ?_
  decide +kernel

theorem step113404 : Forces 17 181 16 [1,3,0,0,9,0,14,0,10,12,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10a0d6106ac735464b41ca92628f34618830c2),(222,p 0x10a0d6106ac735464b41c990628f34618830c2),(223,p 0x10a0d6106ac6b5464b41c990628f34618830c2),(222,p 0x1cd68942078c628b1c318818c2),(444,p 0x1ad68842068c628b1c318818c2)] ?_
  decide +kernel

theorem step113405 : Forces 17 181 16 [1,3,0,0,9,0,14,0,10,12,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x109cc58d62863125cb41c990628f34518828c2),(595,p 0x109cc58d62863125ca41c990628f34518828c2),(119,p 0x109cc58d62863125ca41c990628f2c518828c2),(238,p 0x3263164c841c78c628b1c318818c2),(119,p 0x63184c841c78c628b1c318818c2),(239,p 0x631844841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90262 : Forces 17 181 15 [1,3,0,0,9,0,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113400⟩, step113401⟩, True.intro⟩, step113402⟩, True.intro⟩, step113403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113404⟩, step113405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90263 : Forces 17 181 15 [1,3,0,0,9,0,0,14,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(78,p 0x430a0c5906286b1231882ea92629134618830c2),(387,p 0x430a0c58e628631231882ea92629134618830c2),(233,p 0x859318b2278c628b24318818c2),(1162,p 0x759318b2268c628b1c318818c2),(466,p 0x739c2108)] ?_
  decide +kernel

theorem step90264 : Forces 17 181 15 [1,3,0,0,9,0,0,0,10,12,8,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step90265 : Forces 17 181 15 [1,3,0,0,9,0,0,0,10,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71661 : Forces 17 181 14 [1,3,0,0,9,0,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90259⟩, step90260⟩, True.intro⟩, step90261⟩, step90262⟩, step90263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90264⟩, step90265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53546 : Forces 17 181 13 [1,3,0,0,9,0,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71661
  decide +kernel

theorem step53547 : Forces 17 181 13 [1,3,0,0,9,0,0,0,10,0,8,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc524cae992628f34618830c2),(370,p 0x1ad69729492278c63091c318818c2),(741,p 0x39ce)] ?_
  decide +kernel

theorem step53548 : Forces 17 181 13 [1,3,0,0,9,0,0,0,10,0,8,0,12,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x4283166cc524baa990628f2c518828c2),(1,p 0x42831664b524ba6990628d2c518828c2),(1,p 0x3263165cb5249a278c628b1c318818c2),(3,p 0x3263165ca5249a278c628b1c318818c2),(1,p 0x63185ca52499e68c628b1c318818c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step28828 : Forces 17 181 12 [1,3,0,0,9,0,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53541⟩, step53542⟩, True.intro⟩, step53543⟩, step53544⟩, step53545⟩, True.intro⟩, step53546⟩, True.intro⟩, step53547⟩, step53548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12009 : Forces 17 181 11 [1,3,0,0,9,0,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28828
  decide +kernel

end Pure17L181
