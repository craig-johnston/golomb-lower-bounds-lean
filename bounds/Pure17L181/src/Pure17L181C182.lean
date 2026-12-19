import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35316 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,0,7,0,0,5,6,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step35317 : Forces 17 181 13 [1,3,12,0,0,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5111ce7162108)] ?_
  decide +kernel

theorem step75826 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,0,7,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step75827 : Forces 17 181 15 [1,3,14,12,0,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step75828 : Forces 17 181 15 [1,3,0,12,14,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(185,p 0x430a0c59b314932b94730939439c834618830c2),(371,p 0x430a0c59b31492eb94730839439c834618830c2),(185,p 0x4309cc59931492ea92730839439c834618830c2),(185,p 0x216cc62cc96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step95263 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step95264 : Forces 17 181 16 [1,3,15,12,0,9,14,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(357,p 0x2185062cd98a49729071283111ca40c51862883142),(1072,p 0x216cc62cb96a49321071a2948),(2142,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step95265 : Forces 17 181 16 [1,3,0,12,15,9,14,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 13 [(1,p 0x10c283166cc524b96838a4184a0a3c618830c2)] ?_
  decide +kernel

theorem step120065 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step120066 : Forces 17 181 17 [1,3,16,12,0,9,14,15,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x10c283166cc5245a902d4714a3111ca40c51862883142),(1,p 0x3ec98c5972d491a2948)] ?_
  decide +kernel

theorem step120067 : Forces 17 181 17 [1,3,0,12,16,9,14,15,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step120068 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,16,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step120069 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,0,7,16,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step120070 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step95266 : Forces 17 181 16 [1,3,0,12,0,9,14,15,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120066⟩, True.intro⟩, step120067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120068⟩, True.intro⟩, step120069⟩, step120070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120071 : Forces 17 181 17 [1,3,0,12,0,9,14,0,10,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step120072 : Forces 17 181 17 [1,3,16,12,0,9,14,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step120073 : Forces 17 181 17 [1,3,0,12,16,9,14,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step120074 : Forces 17 181 17 [1,3,0,12,0,9,14,16,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(167,p 0x10ba6b16318a1e314824418820c2),(833,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step120075 : Forces 17 181 17 [1,3,0,12,0,9,14,0,10,15,7,16,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step120076 : Forces 17 181 17 [1,3,0,12,0,9,14,0,10,15,7,0,16,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0x85062c731431892e5a0e250622394834618830c2),(333,p 0xc98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step95267 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120072⟩, True.intro⟩, step120073⟩, True.intro⟩, True.intro⟩, step120074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120075⟩, step120076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120077 : Forces 17 181 17 [1,3,0,12,0,9,14,0,10,0,7,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step120078 : Forces 17 181 17 [1,3,16,12,0,9,14,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d60f6acc98a49729071283111ca40c51862883142),(2,p 0x84d6b0b96a49321071a2948),(2,p 0xe6b4b96a49321071a2948)] ?_
  decide +kernel

theorem step120079 : Forces 17 181 17 [1,3,0,12,16,9,14,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 9995 [(526,p 0x8506b083566cc524c96838a4184a0a34618830c2),(263,p 0x8506b0835664c524b948389418420a34618830c2),(527,p 0xa52818c6)] ?_
  decide +kernel

theorem step150351 : Forces 17 181 18 [1,3,0,12,0,9,14,16,10,0,7,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step170506 : Forces 17 181 19 [1,3,17,12,0,9,14,16,10,0,7,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step170507 : Forces 17 181 19 [1,3,17,12,18,9,14,16,10,0,7,15,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step170508 : Forces 17 181 19 [1,3,17,12,0,9,14,16,10,18,7,15,0,5,6,2] [] Required := by
  refine collision 6 9 9 12 40 ?_
  decide +kernel

theorem step170509 : Forces 17 181 19 [1,3,17,12,0,9,14,16,10,0,7,15,18,5,6,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step150352 : Forces 17 181 18 [1,3,17,12,0,9,14,16,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170508⟩, True.intro⟩, True.intro⟩, step170509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150353 : Forces 17 181 18 [1,3,0,12,17,9,14,16,10,0,7,15,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step150354 : Forces 17 181 18 [1,3,0,12,0,9,14,16,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step150355 : Forces 17 181 18 [1,3,0,12,0,9,14,16,10,0,7,15,17,5,6,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step120080 : Forces 17 181 17 [1,3,0,12,0,9,14,16,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step150351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150352⟩, True.intro⟩, step150353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150354⟩, True.intro⟩, True.intro⟩, step150355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120081 : Forces 17 181 17 [1,3,0,12,0,9,14,0,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step120082 : Forces 17 181 17 [1,3,0,12,0,9,14,0,10,0,7,15,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step95268 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step120077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120078⟩, True.intro⟩, step120079⟩, True.intro⟩, True.intro⟩, step120080⟩, True.intro⟩, step120081⟩, True.intro⟩, True.intro⟩, step120082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95269 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,0,7,0,15,5,6,2] [] Required := by
  refine priced 10001 [(625,p 0x10a0c59931492e520e25062239482c518828c2),(208,p 0xe98c5972d492a4a0e21061e314824418820c2),(625,p 0x64c62cb96a49321071a294824318818c2),(209,p 0x64c62cb96a49321071a29481c318818c2)] ?_
  decide +kernel

theorem step75829 : Forces 17 181 15 [1,3,0,12,0,9,14,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95264⟩, True.intro⟩, step95265⟩, True.intro⟩, True.intro⟩, step95266⟩, True.intro⟩, step95267⟩, True.intro⟩, step95268⟩, step95269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95270 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step95271 : Forces 17 181 16 [1,3,15,12,0,9,0,14,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x2164c62cb96a4911ce61a3148)] ?_
  decide +kernel

theorem step95272 : Forces 17 181 16 [1,3,0,12,15,9,0,14,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step95273 : Forces 17 181 16 [1,3,0,12,0,9,15,14,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step95274 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step95275 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a41724e622394834618830c2),(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step95276 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,0,7,0,15,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b314916a41728e622394834618830c2),(666,p 0x19318b2e5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step75830 : Forces 17 181 15 [1,3,0,12,0,9,0,14,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95271⟩, True.intro⟩, step95272⟩, True.intro⟩, step95273⟩, True.intro⟩, True.intro⟩, step95274⟩, True.intro⟩, step95275⟩, step95276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95277 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,14,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step95278 : Forces 17 181 16 [1,3,15,12,0,9,0,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step95279 : Forces 17 181 16 [1,3,0,12,15,9,0,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step95280 : Forces 17 181 16 [1,3,0,12,0,9,15,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step95281 : Forces 17 181 16 [1,3,0,12,0,9,0,15,10,14,7,0,0,5,6,2] [] Required := by
  refine priced 10005 [(556,p 0x2185062c7314318918c41728e622394834618830c2),(555,p 0x859318b18c51320e61e314824418820c2)] ?_
  decide +kernel

theorem step95282 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,14,7,15,0,5,6,2] [] Required := by
  refine priced 42 [(3,p 0x10a0d6106ac6b5465728e622394834618830c2),(1,p 0x7b5a4d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step95283 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,14,7,0,15,5,6,2] [] Required := by
  refine priced 9996 [(227,p 0x10a0c5906287b126572ce626414834618830c2),(1818,p 0x3663164d11ce61a294824318818c2),(910,p 0x8420294a)] ?_
  decide +kernel

theorem step75831 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95278⟩, True.intro⟩, step95279⟩, True.intro⟩, step95280⟩, step95281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95282⟩, step95283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75832 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,0,7,14,0,5,6,2] [] Required := by
  refine priced 10001 [(95,p 0x42835841ab3a629265728e626394834618830c2),(286,p 0x42835841ab3a629265728e622394834618830c2),(95,p 0x42835841ab36629265728e622394834618830c2),(286,p 0x42835841ab3262925d524e622394834618830c2),(857,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step75833 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,0,7,0,14,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662925d728e622394834618830c2),(333,p 0x1b318b325a9255320e61e294824418820c2)] ?_
  decide +kernel

theorem step58622 : Forces 17 181 14 [1,3,0,12,0,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75827⟩, True.intro⟩, step75828⟩, True.intro⟩, step75829⟩, step75830⟩, True.intro⟩, step75831⟩, True.intro⟩, step75832⟩, step75833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35318 : Forces 17 181 13 [1,3,0,12,0,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58622
  decide +kernel

theorem step35319 : Forces 17 181 13 [1,3,0,0,12,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(690,p 0x861418b3662925d728e612728f34618830c2),(230,p 0x3ec98c5972d492678e730b1c318818c2),(229,p 0x36c98c59729492678e730b1c318818c2),(115,p 0xd98c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step75834 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,0,7,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step75835 : Forces 17 181 15 [1,3,14,0,0,9,12,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step95284 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step95285 : Forces 17 181 16 [1,3,15,14,0,9,12,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(357,p 0x2185062cd98a49729071283111ca40c51862883142),(1072,p 0x216cc62cb96a49321071a2948),(2142,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step95286 : Forces 17 181 16 [1,3,0,14,15,9,12,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 13 [(1,p 0x10c283166cc524b96838a4184a0a3c618830c2)] ?_
  decide +kernel

theorem step120083 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step120084 : Forces 17 181 17 [1,3,16,14,0,9,12,15,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 8 [(1,p 0x42c98c5972d491e3148),(1,p 0x42c98c5972d491a2948)] ?_
  decide +kernel

theorem step120085 : Forces 17 181 17 [1,3,0,14,16,9,12,15,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step120086 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,16,7,0,0,5,6,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(167,p 0x10ba6b16318a1e314824418820c2),(833,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step150356 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,0,7,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step150357 : Forces 17 181 18 [1,3,17,14,0,9,12,15,10,0,7,16,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150358 : Forces 17 181 18 [1,3,0,14,17,9,12,15,10,0,7,16,0,5,6,2] [] Required := by
  refine priced 9997 [(625,p 0x2141ac20d59b314918a40b51c528c34618830c2),(312,p 0x426b5864b524529024418820c2)] ?_
  decide +kernel

theorem step150359 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,17,7,16,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step150360 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,0,7,16,17,5,6,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step120087 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,0,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step150356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150357⟩, True.intro⟩, step150358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150359⟩, True.intro⟩, True.intro⟩, step150360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120088 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step95287 : Forces 17 181 16 [1,3,0,14,0,9,12,15,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120084⟩, True.intro⟩, step120085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120086⟩, True.intro⟩, step120087⟩, step120088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120089 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step120090 : Forces 17 181 17 [1,3,16,14,0,9,12,0,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step120091 : Forces 17 181 17 [1,3,0,14,16,9,12,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step120092 : Forces 17 181 17 [1,3,0,14,0,9,12,16,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(167,p 0x10ba6b16318a1e314824418820c2),(833,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step150361 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,15,7,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step150362 : Forces 17 181 18 [1,3,17,14,0,9,12,0,10,15,7,16,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150363 : Forces 17 181 18 [1,3,0,14,17,9,12,0,10,15,7,16,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step150364 : Forces 17 181 18 [1,3,0,14,0,9,12,17,10,15,7,16,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step150365 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,15,7,16,17,5,6,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step120093 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,15,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step150361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150362⟩, True.intro⟩, step150363⟩, True.intro⟩, True.intro⟩, step150364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120094 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,15,7,0,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step95288 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120090⟩, True.intro⟩, step120091⟩, True.intro⟩, True.intro⟩, step120092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120093⟩, step120094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120095 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,0,7,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step120096 : Forces 17 181 17 [1,3,16,14,0,9,12,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step120097 : Forces 17 181 17 [1,3,0,14,16,9,12,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 9995 [(526,p 0x8506b083566cc524c96838a4184a0a34618830c2),(263,p 0x8506b0835664c524b948389418420a34618830c2),(527,p 0xa52818c6)] ?_
  decide +kernel

theorem step150366 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,0,7,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step150367 : Forces 17 181 18 [1,3,17,14,0,9,12,16,10,0,7,15,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150368 : Forces 17 181 18 [1,3,0,14,17,9,12,16,10,0,7,15,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step170510 : Forces 17 181 19 [1,3,0,14,0,9,12,16,10,17,7,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step170511 : Forces 17 181 19 [1,3,18,14,0,9,12,16,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step170512 : Forces 17 181 19 [1,3,0,14,18,9,12,16,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step170513 : Forces 17 181 19 [1,3,0,14,0,9,12,16,10,17,7,15,18,5,6,2] [] Required := by
  refine collision 6 9 11 14 38 ?_
  decide +kernel

theorem step150369 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,17,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170511⟩, True.intro⟩, step170512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150370 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,0,7,15,17,5,6,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step120098 : Forces 17 181 17 [1,3,0,14,0,9,12,16,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step150366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150367⟩, True.intro⟩, step150368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150369⟩, True.intro⟩, True.intro⟩, step150370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150371 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,16,7,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step150372 : Forces 17 181 18 [1,3,17,14,0,9,12,0,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150373 : Forces 17 181 18 [1,3,0,14,17,9,12,0,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step150374 : Forces 17 181 18 [1,3,0,14,0,9,12,17,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step150375 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,16,7,15,17,5,6,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step120099 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,16,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step150371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150372⟩, True.intro⟩, step150373⟩, True.intro⟩, True.intro⟩, step150374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120100 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,0,7,15,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step95289 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step120095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120096⟩, True.intro⟩, step120097⟩, True.intro⟩, True.intro⟩, step120098⟩, True.intro⟩, step120099⟩, True.intro⟩, True.intro⟩, step120100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95290 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,0,7,0,15,5,6,2] [] Required := by
  refine priced 10001 [(625,p 0x10a0c59931492e520e25062239482c518828c2),(208,p 0xe98c5972d492a4a0e21061e314824418820c2),(625,p 0x64c62cb96a49321071a294824318818c2),(209,p 0x64c62cb96a49321071a29481c318818c2)] ?_
  decide +kernel

theorem step75836 : Forces 17 181 15 [1,3,0,14,0,9,12,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95285⟩, True.intro⟩, step95286⟩, True.intro⟩, True.intro⟩, step95287⟩, True.intro⟩, step95288⟩, True.intro⟩, step95289⟩, step95290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75837 : Forces 17 181 15 [1,3,0,0,14,9,12,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b31492e5a0e290612828f34618830c2),(666,p 0x3ac98c597294912840b1c318818c2)] ?_
  decide +kernel

theorem step75838 : Forces 17 181 15 [1,3,0,0,0,9,12,14,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(538,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(161,p 0x10ba6b1664b52452903cd24418820c2),(215,p 0x85b318b2e5a923cb24418820c2),(376,p 0x759318b2e52923491c318818c2),(54,p 0x1b64c62c52942c91c318818c2)] ?_
  decide +kernel

theorem step75839 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step75840 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,0,7,14,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step75841 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,0,7,0,14,5,6,2] [] Required := by
  refine priced 9999 [(617,p 0x21418b3662925cb41c520c44f34618830c2),(247,p 0x1d318b2e5a9254941c4a0c3cd24418820c2),(124,p 0xe98c5972d4926420e3491c318818c2),(247,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step58623 : Forces 17 181 14 [1,3,0,0,0,9,12,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75835⟩, step75836⟩, step75837⟩, True.intro⟩, True.intro⟩, step75838⟩, True.intro⟩, step75839⟩, True.intro⟩, step75840⟩, step75841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35320 : Forces 17 181 13 [1,3,0,0,0,9,12,0,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58623
  decide +kernel

theorem step35321 : Forces 17 181 13 [1,3,0,0,0,9,0,12,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 9996 [(619,p 0x861418b36629231482e51cc4cf34618830c2),(45,p 0x85b318b325a9229482641cc34d24418820c2),(66,p 0x85b318b2e5a9229482641cc34b24418820c2),(133,p 0x42d98c5972d492641cc34b24418820c2),(66,p 0x42d98c5972d492239cc34b24418820c2),(22,p 0x42c98c5972d492239cc34924318818c2),(155,p 0x3ac98c59729492239cc34924318818c2)] ?_
  decide +kernel

theorem step35322 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,12,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(417,p 0x861418b1cc50d624cae51cc4cf34618830c2),(416,p 0x42d98c58c628aa641cc3cd24418820c2),(834,p 0x1d64c62c99e39cc3491c318818c2),(416,p 0x1ce7162108)] ?_
  decide +kernel

theorem step35323 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,0,7,12,0,5,6,2] [] Required := by
  refine priced 10004 [(270,p 0x8506b0835674c524cae51cc4cf34618830c2),(271,p 0x8506b083566cc524cae51cc4cf34618830c2),(270,p 0x8506b0735664c524ba649cc3cd2c518828c2),(270,p 0x294a2239ce2c91c318818c2),(270,p 0x52941ce71218c6),(541,p 0x39ce)] ?_
  decide +kernel

theorem step35324 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,0,7,0,12,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x42831684c524cae51cc4cf34618830c2),(51,p 0x4283166cc524bae51cc44f34618830c2),(100,p 0x427b1664c524bae49cc44f34518828c2),(244,p 0x42731664c524baa49cc44f34518828c2),(99,p 0x42731664c524baa49cc44f2c518828c2),(300,p 0x3a631664b524aa641cc3cd24418820c2),(191,p 0x3263165ca5249a239cc34b24318818c2),(4,p 0x3263165ca5249a239cc34b1c318818c2),(4,p 0x3263165ca5248a239cc34b1c318818c2),(144,p 0x3263165ca5248a239cc3491c318818c2),(78,p 0x6318294a2239ce2c91c318818c2),(27,p 0xc630529444739c59218c6)] ?_
  decide +kernel

theorem step17483 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step35316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35317⟩, step35318⟩, step35319⟩, True.intro⟩, step35320⟩, step35321⟩, True.intro⟩, step35322⟩, True.intro⟩, step35323⟩, step35324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7204 : Forces 17 181 11 [1,3,0,0,0,9,0,0,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 15 ?_ step17483
  decide +kernel

theorem step7205 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,10,7,0,0,5,6,2] [] Required := by
  refine priced 9999 [(36,p 0x10c28316418a3acae59cc5513c718838c2),(239,p 0x10c28316418a32cae51cc4d134618830c2),(152,p 0x10c28316358a32cae51cc4cf34618830c2),(64,p 0x10b66316318a2eaa641cc3cd24418820c2),(507,p 0x10b66316318a2eaa241cc3cd24418820c2),(64,p 0x10b66316318a2eaa241cc3cb24418820c2),(56,p 0x759318b2a8a239cc3491c318818c2),(60,p 0x6d9318b2a8a239cc3491c318818c2),(56,p 0x6d9318b2a89e39cc3491c318818c2),(91,p 0x6d9318b2a89e39cc2c91c318818c2),(56,p 0x1b318c2a89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step7206 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,0,7,10,0,5,6,2] [] Required := by
  refine priced 10001 [(241,p 0x10a0d6106aceb2cae51cc4cf34618830c2),(241,p 0x10a0d6106acdb2cae51cc44f34618830c2),(241,p 0x10a0d6106acdb2bae51cc44f34618830c2),(361,p 0x35ad2a9a239ce2c91c318818c2),(241,p 0x154d11ce71218c6)] ?_
  decide +kernel

theorem step7207 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,0,7,0,10,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x85062d0b2cae51cc4cf34618830c2),(51,p 0x85062cdb2bae51cc44f34618830c2),(100,p 0x84f62ccb2bae49cc44f34518828c2),(244,p 0x84e62ccb2baa49cc44f34518828c2),(99,p 0x84e62ccb2baa49cc44f2c518828c2),(300,p 0x74c62ccaeaa641cc3cd24418820c2),(191,p 0x64c62cbaa9a239cc34b24318818c2),(4,p 0x64c62cbaa9a239cc34b1c318818c2),(4,p 0x64c62cbaa8a239cc34b1c318818c2),(144,p 0x64c62cbaa8a239cc3491c318818c2),(78,p 0x318c2a9a239ce2c91c318818c2),(27,p 0x631855344739c59218c6)] ?_
  decide +kernel

theorem step7208 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,7,0,0,5,6,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb2c9683954cf34618830c2),(4,p 0x2185062cdb2b96839544f34618830c2),(12,p 0x2184e62cdb2b94839344f34518828c2),(8,p 0x216cc62ccaea9283913cb24418820c2),(4,p 0x1b64c62cbaa890838f3491c318818c2),(2,p 0x1b318c2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step7209 : Forces 17 181 11 [1,3,10,0,0,0,9,0,0,0,7,0,0,5,6,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

end Pure17L181
