import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25682 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step25683 : Forces 17 181 12 [1,3,11,0,0,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step47490 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step47491 : Forces 17 181 13 [1,3,12,11,0,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47492 : Forces 17 181 13 [1,3,0,11,12,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 82 [(2,p 0x430a0c590628db25a0e54931441883c718838c2),(2,p 0x4309cc58d628cae5a0e4c831439882c518828c2),(2,p 0x42f9ac58c628cae520e44831439882c518828c2),(1,p 0x42d98c58c628baa4a0e44731431882c518828c2),(1,p 0x42d98c58c628baa4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step47493 : Forces 17 181 13 [1,3,0,11,0,12,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x430a0c590628db2620e2d062641483c718838c2),(167,p 0x42d98c58c628baa4a0e21061e314824418820c2),(500,p 0x42d98c58c628baa420e21061e314824418820c2),(167,p 0x42d98c58c628baa420e21061e294824418820c2)] ?_
  decide +kernel

theorem step83641 : Forces 17 181 15 [1,3,0,11,0,0,9,12,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step83642 : Forces 17 181 15 [1,3,14,11,0,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step157227 : Forces 17 181 18 [1,3,0,11,14,0,9,12,0,6,10,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step157228 : Forces 17 181 18 [1,3,17,11,14,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157229 : Forces 17 181 18 [1,3,0,11,14,17,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 9996 [(111,p 0x861418b20c51b312818938b498524a3c718838c2),(333,p 0x861418b20c519312816938a4984a4a3c718838c2),(556,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step157230 : Forces 17 181 18 [1,3,0,11,14,0,9,12,17,6,10,0,0,8,5,2] [] Required := by
  refine priced 25 [(2,p 0x4309ac58d62863124c831439882c518828c2),(1,p 0x216cc62c631444731431882c418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step172503 : Forces 17 181 19 [1,3,0,11,14,0,9,12,0,6,10,17,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step172504 : Forces 17 181 19 [1,3,18,11,14,0,9,12,0,6,10,17,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 33 ?_
  decide +kernel

theorem step172505 : Forces 17 181 19 [1,3,0,11,14,18,9,12,0,6,10,17,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step172506 : Forces 17 181 19 [1,3,0,11,14,0,9,12,18,6,10,17,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5444831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step172507 : Forces 17 181 19 [1,3,0,11,14,0,9,12,0,6,10,17,18,8,5,2] [] Required := by
  refine collision 9 12 12 16 33 ?_
  decide +kernel

theorem step157231 : Forces 17 181 18 [1,3,0,11,14,0,9,12,0,6,10,17,0,8,5,2] [] Required := by
  refine splitGap ?_ step172503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172504⟩, True.intro⟩, True.intro⟩, step172505⟩, True.intro⟩, True.intro⟩, step172506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157232 : Forces 17 181 18 [1,3,0,11,14,0,9,12,0,6,10,0,17,8,5,2] [] Required := by
  refine collision 3 5 12 14 25 ?_
  decide +kernel

theorem step131409 : Forces 17 181 17 [1,3,0,11,14,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step157227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157228⟩, True.intro⟩, True.intro⟩, step157229⟩, True.intro⟩, True.intro⟩, step157230⟩, True.intro⟩, True.intro⟩, step157231⟩, step157232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104309 : Forces 17 181 16 [1,3,0,11,14,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step131409
  decide +kernel

theorem step83643 : Forces 17 181 15 [1,3,0,11,14,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104309
  decide +kernel

theorem step83644 : Forces 17 181 15 [1,3,0,11,0,14,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 9997 [(120,p 0x2185062c831464c4a0624e2d262641483c718838c2),(241,p 0x2185062c831464c4a05a4e29262241483c618830c2),(723,p 0x10b66316318a2e525025271e314824418820c2),(121,p 0x85b318b18c51729281e314824418820c2),(361,p 0x6318)] ?_
  decide +kernel

theorem step83645 : Forces 17 181 15 [1,3,0,11,0,0,9,12,14,6,10,0,0,8,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c28316358a18c48c620aa6394834618830c2),(1,p 0x861398b1ac50c6249a2394834518828c2),(2,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step83646 : Forces 17 181 15 [1,3,0,11,0,0,9,12,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step83647 : Forces 17 181 15 [1,3,0,11,0,0,9,12,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 10002 [(175,p 0x10a0c590628c96940b49caa239482c518828c2),(527,p 0x109ac58d628b96940a49c8a239482c518828c2),(614,p 0xd98c58c628b94940949c89e294824418820c2),(526,p 0x1a294a)] ?_
  decide +kernel

theorem step67854 : Forces 17 181 14 [1,3,0,11,0,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83642⟩, True.intro⟩, step83643⟩, step83644⟩, True.intro⟩, True.intro⟩, step83645⟩, True.intro⟩, True.intro⟩, step83646⟩, step83647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47494 : Forces 17 181 13 [1,3,0,11,0,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67854
  decide +kernel

theorem step47495 : Forces 17 181 13 [1,3,0,11,0,0,9,0,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(291,p 0x430a0c590628731264c41cbaa49483c718838c2),(33,p 0x4309ac58d62863125cb41c99e39482c518828c2),(129,p 0x42f9ac58c62863125ca41c89e39482c518828c2),(291,p 0x216cc62c631454941c79e314824418820c2),(389,p 0x216cc62c631454841c79a294824418820c2),(97,p 0xc630421034529418c6)] ?_
  decide +kernel

theorem step47496 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(212,p 0x42835841ab20d51b64c41cba641483c718838c2),(63,p 0x42835841ab20d51b64c41caa641483c718838c2),(213,p 0x42835841ab20d51b64c41caa2394834618830c2),(12,p 0x42835839ab1ad51964b41c9a2394834518828c2),(100,p 0x42835835ab1ad5195ca41c8a239482c518828c2),(575,p 0x1ad69544841c796294824318818c2)] ?_
  decide +kernel

theorem step47497 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,6,10,0,12,8,5,2] [] Required := by
  refine priced 9998 [(185,p 0x21418b20c51b5cb41caa241483c718838c2),(185,p 0x21398b1ac5195cb41c9a2394834518828c2),(93,p 0x21398b1ac5195ca41c9a2394834518828c2),(185,p 0x21398b1ac5195ca41c9a239482c518828c2),(93,p 0x1b318b18c51754941c89e314824418820c2),(278,p 0x1b318b18c51754941c89e294824418820c2),(92,p 0xd98c59754941c89e294824418820c2)] ?_
  decide +kernel

theorem step25684 : Forces 17 181 12 [1,3,0,11,0,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47491⟩, True.intro⟩, step47492⟩, step47493⟩, True.intro⟩, step47494⟩, step47495⟩, True.intro⟩, True.intro⟩, step47496⟩, step47497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47498 : Forces 17 181 13 [1,3,0,0,11,0,9,0,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step47499 : Forces 17 181 13 [1,3,12,0,11,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47500 : Forces 17 181 13 [1,3,0,12,11,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 82 [(2,p 0x430a0c590628db25a0e54931441883c718838c2),(2,p 0x4309cc58d628cae5a0e4c831439882c518828c2),(2,p 0x42f9ac58c628cae520e44831439882c518828c2),(1,p 0x42d98c58c628baa4a0e44731431882c518828c2),(1,p 0x42d98c58c628baa4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step47501 : Forces 17 181 13 [1,3,0,0,11,12,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(499,p 0x430a0c590628db25a0e2d061482913c718838c2),(23,p 0x42d98c58c628bae520e210610828f2c518828c2),(45,p 0x216cc62c63145d5250710830b24418820c2),(68,p 0x859318b2a890838b1c318818c2),(295,p 0x1d318c2a890838b1c318818c2),(22,p 0x6cc630a90840b1c318818c2),(295,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step83648 : Forces 17 181 15 [1,3,0,0,11,0,9,12,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step83649 : Forces 17 181 15 [1,3,14,0,11,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step157233 : Forces 17 181 18 [1,3,0,14,11,0,9,12,0,6,10,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step157234 : Forces 17 181 18 [1,3,17,14,11,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157235 : Forces 17 181 18 [1,3,0,14,11,17,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(208,p 0x861418b20c51b312818938b498524a3c718838c2),(209,p 0x861418b20c519312816938a4984a4a3c718838c2),(416,p 0x2174d62c63145cb4a0524e2c518828c2)] ?_
  decide +kernel

theorem step157236 : Forces 17 181 18 [1,3,0,14,11,0,9,12,17,6,10,0,0,8,5,2] [] Required := by
  refine priced 25 [(2,p 0x4309ac58d62863124c831439882c518828c2),(1,p 0x216cc62c631444731431882c418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step157237 : Forces 17 181 18 [1,3,0,14,11,0,9,12,0,6,10,17,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ac83546cc4a0624e5ca31441883c718838c2),(334,p 0x10a0d60e6ac6b5464b4a0524e44831439882c518828c2),(333,p 0x1ad68a4a4318c1c318818c2),(333,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step157238 : Forces 17 181 18 [1,3,0,14,11,0,9,12,0,6,10,0,17,8,5,2] [] Required := by
  refine collision 3 5 12 14 25 ?_
  decide +kernel

theorem step131410 : Forces 17 181 17 [1,3,0,14,11,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step157233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157234⟩, True.intro⟩, True.intro⟩, step157235⟩, True.intro⟩, True.intro⟩, step157236⟩, True.intro⟩, True.intro⟩, step157237⟩, step157238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104310 : Forces 17 181 16 [1,3,0,14,11,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step131410
  decide +kernel

theorem step83650 : Forces 17 181 15 [1,3,0,14,11,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104310
  decide +kernel

theorem step83651 : Forces 17 181 15 [1,3,0,0,11,14,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(542,p 0x2185062c831464c4a05a4e2d261492913c718838c2),(54,p 0x85b318b18c517292812938b1c318818c2),(109,p 0x84c630a92940b1c318818c2),(54,p 0x84c630a9294091c318818c2),(108,p 0x1b318c1494891c318818c2),(298,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step83652 : Forces 17 181 15 [1,3,0,0,11,0,9,12,14,6,10,0,0,8,5,2] [] Required := by
  refine priced 9998 [(17,p 0x2185062c831441891ac40c61cb9662933c718838c2),(101,p 0x2185062c8314358918c40c61cb9662933c718838c2),(17,p 0x2185062c8314358918c40c61cb96629134618830c2),(541,p 0x861398b1ac50c624990628f34518828c2),(271,p 0x42d98c58c62888e628b24418820c2),(329,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step83653 : Forces 17 181 15 [1,3,0,0,11,0,9,12,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step83654 : Forces 17 181 15 [1,3,0,0,11,0,9,12,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 9999 [(173,p 0x10a0c590628d98940b49cb94629134618830c2),(606,p 0x109cc58d628b96940a49c890628f2c518828c2),(693,p 0x63185494a078c628b1c318818c2),(130,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step67855 : Forces 17 181 14 [1,3,0,0,11,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83649⟩, step83650⟩, True.intro⟩, step83651⟩, True.intro⟩, True.intro⟩, step83652⟩, True.intro⟩, True.intro⟩, step83653⟩, step83654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47502 : Forces 17 181 13 [1,3,0,0,11,0,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67855
  decide +kernel

theorem step47503 : Forces 17 181 13 [1,3,0,0,11,0,9,0,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 10004 [(331,p 0x430a0c590628731264c41cb9462913c718838c2),(82,p 0x42f9ac58c62863125ca41c88e628f2c518828c2),(83,p 0x216cc62c631454941c78e628d2c418820c2),(578,p 0x216cc62c631454941c78e628b24418820c2),(83,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step47504 : Forces 17 181 13 [1,3,0,0,11,0,9,0,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(104,p 0x42835841ab20d51b64c41cb9462913c718838c2),(313,p 0x42835841ab20d51b64c41ca9262913c718838c2),(208,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(208,p 0x6b5a55121070c630b1c318818c2),(417,p 0x6b5a55121070c63091c318818c2)] ?_
  decide +kernel

theorem step47505 : Forces 17 181 13 [1,3,0,0,11,0,9,0,0,6,10,0,12,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x21418b1cc5195cb41c990628f2c518828c2),(371,p 0x21398b1ac5175ca41c890628f2c518828c2),(1111,p 0x18c61544841c78c628b1c318818c2),(370,p 0xa9084063182108)] ?_
  decide +kernel

theorem step25685 : Forces 17 181 12 [1,3,0,0,11,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47499⟩, step47500⟩, True.intro⟩, step47501⟩, True.intro⟩, step47502⟩, step47503⟩, True.intro⟩, True.intro⟩, step47504⟩, step47505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25686 : Forces 17 181 12 [1,3,0,0,0,11,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10010 [(34,p 0x861418b20c52164c41c5a0c5513c718838c2),(67,p 0x861418b20c52164b41c5a0c5513c718838c2),(33,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(268,p 0x861418b20c51964b41c5a0c4d13c718838c2),(34,p 0x861418b20c51964b41c5a0c45134618830c2),(67,p 0x85b318b18c51754941c420c3cd24418820c2),(335,p 0x85b318b18c51754941c420c3cb24418820c2),(67,p 0x85b318b18c5174c841c420c3cb24418820c2),(251,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step47506 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47507 : Forces 17 181 13 [1,3,12,0,0,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83655 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step83656 : Forces 17 181 15 [1,3,14,12,0,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step157239 : Forces 17 181 18 [1,3,0,12,14,0,9,11,0,6,10,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step157240 : Forces 17 181 18 [1,3,17,12,14,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step157241 : Forces 17 181 18 [1,3,0,12,14,17,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step157242 : Forces 17 181 18 [1,3,0,12,14,0,9,11,17,6,10,0,0,8,5,2] [] Required := by
  refine priced 25 [(2,p 0x4309ac58d62863124c831439882c518828c2),(1,p 0x216cc62c631444731431882c418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step157243 : Forces 17 181 18 [1,3,0,12,14,0,9,11,0,6,10,17,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ac83546cc4a0624e5c931441883c718838c2),(334,p 0x10a0d60e6ac6b5464b4a05a4e4c831439882c518828c2),(666,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step157244 : Forces 17 181 18 [1,3,0,12,14,0,9,11,0,6,10,0,17,8,5,2] [] Required := by
  refine priced 5001 [(147,p 0x85062c731464b4a05a4e4c8314418834518828c2),(147,p 0x84e62c6b145cb4a0524e44831439882c518828c2),(368,p 0x366316318a2e5250252722398a24418820c2)] ?_
  decide +kernel

theorem step131411 : Forces 17 181 17 [1,3,0,12,14,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step157239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157240⟩, True.intro⟩, True.intro⟩, step157241⟩, True.intro⟩, True.intro⟩, step157242⟩, True.intro⟩, True.intro⟩, step157243⟩, step157244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104311 : Forces 17 181 16 [1,3,0,12,14,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step131411
  decide +kernel

theorem step83657 : Forces 17 181 15 [1,3,0,12,14,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104311
  decide +kernel

theorem step83658 : Forces 17 181 15 [1,3,0,12,0,14,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 9997 [(120,p 0x2185062c831464c4a0624e2d262641483c718838c2),(241,p 0x2185062c831464c4a05a4e29262241483c618830c2),(723,p 0x10b66316318a2e525025271e314824418820c2),(121,p 0x85b318b18c51729281e314824418820c2),(361,p 0x6318)] ?_
  decide +kernel

theorem step83659 : Forces 17 181 15 [1,3,0,12,0,0,9,11,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83660 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step83661 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 10002 [(175,p 0x10a0c590628c96940b49caa239482c518828c2),(527,p 0x109ac58d628b96940a49c8a239482c518828c2),(614,p 0xd98c58c628b94940949c89e294824418820c2),(526,p 0x1a294a)] ?_
  decide +kernel

theorem step67856 : Forces 17 181 14 [1,3,0,12,0,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83656⟩, True.intro⟩, step83657⟩, step83658⟩, True.intro⟩, True.intro⟩, step83659⟩, True.intro⟩, True.intro⟩, step83660⟩, step83661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47508 : Forces 17 181 13 [1,3,0,12,0,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67856
  decide +kernel

theorem step83662 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step83663 : Forces 17 181 15 [1,3,14,0,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step157245 : Forces 17 181 18 [1,3,0,14,12,0,9,11,0,6,10,0,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step157246 : Forces 17 181 18 [1,3,17,14,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step157247 : Forces 17 181 18 [1,3,0,14,12,17,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step157248 : Forces 17 181 18 [1,3,0,14,12,0,9,11,17,6,10,0,0,8,5,2] [] Required := by
  refine priced 25 [(2,p 0x4309ac58d62863124c831439882c518828c2),(1,p 0x216cc62c631444731431882c418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step157249 : Forces 17 181 18 [1,3,0,14,12,0,9,11,0,6,10,17,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ac83546cc4a0624e5c931441883c718838c2),(334,p 0x10a0d60e6ac6b5464b4a05a4e4c831439882c518828c2),(666,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step157250 : Forces 17 181 18 [1,3,0,14,12,0,9,11,0,6,10,0,17,8,5,2] [] Required := by
  refine priced 5001 [(147,p 0x85062c731464b4a05a4e4c8314418834518828c2),(147,p 0x84e62c6b145cb4a0524e44831439882c518828c2),(368,p 0x366316318a2e5250252722398a24418820c2)] ?_
  decide +kernel

theorem step131412 : Forces 17 181 17 [1,3,0,14,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step157245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157246⟩, True.intro⟩, True.intro⟩, step157247⟩, True.intro⟩, True.intro⟩, step157248⟩, True.intro⟩, True.intro⟩, step157249⟩, step157250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104312 : Forces 17 181 16 [1,3,0,14,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step131412
  decide +kernel

theorem step83664 : Forces 17 181 15 [1,3,0,14,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104312
  decide +kernel

theorem step83665 : Forces 17 181 15 [1,3,0,0,12,14,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(542,p 0x2185062c831464c4a05a4e2d261492913c718838c2),(54,p 0x85b318b18c517292812938b1c318818c2),(109,p 0x84c630a92940b1c318818c2),(54,p 0x84c630a9294091c318818c2),(108,p 0x1b318c1494891c318818c2),(298,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step83666 : Forces 17 181 15 [1,3,0,0,12,0,9,11,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83667 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step83668 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 9999 [(173,p 0x10a0c590628d98940b49cb94629134618830c2),(606,p 0x109cc58d628b96940a49c890628f2c518828c2),(693,p 0x63185494a078c628b1c318818c2),(130,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step67857 : Forces 17 181 14 [1,3,0,0,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83663⟩, step83664⟩, True.intro⟩, step83665⟩, True.intro⟩, True.intro⟩, step83666⟩, True.intro⟩, True.intro⟩, step83667⟩, step83668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47509 : Forces 17 181 13 [1,3,0,0,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67857
  decide +kernel

theorem step47510 : Forces 17 181 13 [1,3,0,0,0,12,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10005 [(132,p 0x430a0c590628d98940b49c5a4c5513c718838c2),(166,p 0x430a0c590628c98940b49c5a4c4d13c718838c2),(33,p 0x430a0c590628c98940b49c5a4c4d13c618830c2),(99,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(33,p 0x430a0c590628c96940b49c524c45134618830c2),(430,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(314,p 0x6cc6304a522c91c318818c2),(132,p 0x2108)] ?_
  decide +kernel

theorem step47511 : Forces 17 181 13 [1,3,0,0,0,0,9,11,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c4154cf34618830c2),(4,p 0x10c28316358a18c49544f34618830c2),(12,p 0x10c27316358a18c49344f34518828c2),(8,p 0x85b318b18c5113cb24418820c2),(4,p 0x36c98c58f3491c318818c2),(2,p 0xd98c60d2c91c318818c2)] ?_
  decide +kernel

theorem step47512 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x42835841ab20d51b312818939745134618830c2),(513,p 0x35ad14948f3491c318818c2),(769,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47513 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step25687 : Forces 17 181 12 [1,3,0,0,0,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47507⟩, step47508⟩, step47509⟩, step47510⟩, True.intro⟩, True.intro⟩, step47511⟩, True.intro⟩, True.intro⟩, step47512⟩, step47513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25688 : Forces 17 181 12 [1,3,0,0,0,0,9,0,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10004 [(287,p 0x861418b20c510624c9883975513c718838c2),(215,p 0x85d318b18c50c624b9483913cf2c518828c2),(358,p 0x42d98c58c628a9283913cb24418820c2),(215,p 0x42d98c58c628a90838f3cb24418820c2),(108,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step25689 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(236,p 0x8506b0835641aa36c9883974d13c718838c2),(315,p 0x8506b0835641aa32c98839545134618830c2),(158,p 0x1d35ac2e990838f34b24418820c2),(157,p 0xd6b4a90840f2c91c318818c2),(315,p 0xd6b4990840d2c91c318818c2),(315,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step25690 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 10000 [(44,p 0x428316418a36c9683974d134618830c2),(438,p 0x428316398a32b96839344f2c518828c2),(220,p 0x3a6b16318a2ea9283913cd24418820c2),(175,p 0x366316318a2ea9283913cb24418820c2),(1053,p 0x318c2a890838f34b1c318818c2)] ?_
  decide +kernel

theorem step10410 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25683⟩, step25684⟩, step25685⟩, step25686⟩, True.intro⟩, step25687⟩, step25688⟩, True.intro⟩, True.intro⟩, step25689⟩, step25690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25691 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step25692 : Forces 17 181 12 [1,3,11,0,0,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

end Pure17L181
