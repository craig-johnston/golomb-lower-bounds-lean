import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5074 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5075 : Forces 15 137 11 [1,3,10,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step11429 : Forces 15 137 12 [1,3,0,10,0,6,0,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step11430 : Forces 15 137 12 [1,3,11,10,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step11431 : Forces 15 137 12 [1,3,0,10,11,6,0,0,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(500,p 0x75d39492ea94730939441c83c618830c2),(167,p 0x75d39492e992730839439c834618830c2),(250,p 0x3ab94a4954c839839ca24418820c2),(83,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21192 : Forces 15 137 13 [1,3,0,10,0,6,11,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21193 : Forces 15 137 13 [1,3,12,10,0,6,11,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21194 : Forces 15 137 13 [1,3,0,10,12,6,11,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step21195 : Forces 15 137 13 [1,3,0,10,0,6,11,12,8,0,0,9,5,2] [] Required := by
  refine priced 9996 [(45,p 0x3ae9ca48e5205a8e2d462a494834618830c2),(270,p 0x3ae98a48b520528e294626414834618830c2),(1036,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step30697 : Forces 15 137 14 [1,3,0,10,0,6,11,0,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30698 : Forces 15 137 14 [1,3,13,10,0,6,11,0,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30699 : Forces 15 137 14 [1,3,0,10,13,6,11,0,8,12,0,9,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step30700 : Forces 15 137 14 [1,3,0,10,0,6,11,13,8,12,0,9,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d22d6826414834618830c2),(667,p 0x3a5ad42d691e314824418820c2),(333,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30701 : Forces 15 137 14 [1,3,0,10,0,6,11,0,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21196 : Forces 15 137 13 [1,3,0,10,0,6,11,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30698⟩, True.intro⟩, step30699⟩, True.intro⟩, True.intro⟩, step30700⟩, True.intro⟩, True.intro⟩, step30701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21197 : Forces 15 137 13 [1,3,0,10,0,6,11,0,8,0,12,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step11432 : Forces 15 137 12 [1,3,0,10,0,6,11,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step21192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21193⟩, True.intro⟩, step21194⟩, True.intro⟩, True.intro⟩, step21195⟩, True.intro⟩, step21196⟩, step21197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21198 : Forces 15 137 13 [1,3,0,10,0,6,0,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21199 : Forces 15 137 13 [1,3,12,10,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21200 : Forces 15 137 13 [1,3,0,10,12,6,0,11,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3ae9ca48b520a94730939441c834618830c2),(185,p 0x3ad96a48a520992730839439c834618830c2),(185,p 0x1d5cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21201 : Forces 15 137 13 [1,3,0,10,0,6,12,11,8,0,0,9,5,2] [] Required := by
  refine priced 9996 [(45,p 0x3ae9ca48e5205a8e2d462a494834618830c2),(270,p 0x3ae98a48b520528e294626414834618830c2),(1036,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step30702 : Forces 15 137 14 [1,3,0,10,0,6,0,11,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30703 : Forces 15 137 14 [1,3,13,10,0,6,0,11,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30704 : Forces 15 137 14 [1,3,0,10,13,6,0,11,8,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30705 : Forces 15 137 14 [1,3,0,10,0,6,13,11,8,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step30706 : Forces 15 137 14 [1,3,0,10,0,6,0,11,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21202 : Forces 15 137 13 [1,3,0,10,0,6,0,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30703⟩, True.intro⟩, step30704⟩, True.intro⟩, step30705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21203 : Forces 15 137 13 [1,3,0,10,0,6,0,11,8,0,12,9,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11433 : Forces 15 137 12 [1,3,0,10,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step21198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21199⟩, True.intro⟩, step21200⟩, True.intro⟩, step21201⟩, True.intro⟩, True.intro⟩, step21202⟩, step21203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21204 : Forces 15 137 13 [1,3,0,10,0,6,0,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21205 : Forces 15 137 13 [1,3,12,10,0,6,0,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21206 : Forces 15 137 13 [1,3,0,10,12,6,0,0,8,11,0,9,5,2] [] Required := by
  refine priced 10002 [(426,p 0x3a72d439692ea94730939441c83c618830c2),(106,p 0x3a72d431692ea92730839439c834618830c2),(213,p 0x3a72d431692ea92730839439c834518828c2),(106,p 0x3a72d42d692a992730739439c834518828c2)] ?_
  decide +kernel

theorem step30707 : Forces 15 137 14 [1,3,0,10,0,6,12,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30708 : Forces 15 137 14 [1,3,13,10,0,6,12,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30709 : Forces 15 137 14 [1,3,0,10,13,6,12,0,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step39015 : Forces 15 137 16 [1,3,0,10,0,6,12,13,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39016 : Forces 15 137 16 [1,3,15,10,0,6,12,13,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39017 : Forces 15 137 16 [1,3,0,10,15,6,12,13,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39018 : Forces 15 137 16 [1,3,0,10,0,6,12,13,8,11,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36212 : Forces 15 137 15 [1,3,0,10,0,6,12,13,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39016⟩, True.intro⟩, step39017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30710 : Forces 15 137 14 [1,3,0,10,0,6,12,13,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36212
  decide +kernel

theorem step30711 : Forces 15 137 14 [1,3,0,10,0,6,12,0,8,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21207 : Forces 15 137 13 [1,3,0,10,0,6,12,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30708⟩, True.intro⟩, step30709⟩, True.intro⟩, True.intro⟩, step30710⟩, True.intro⟩, True.intro⟩, step30711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30712 : Forces 15 137 14 [1,3,0,10,0,6,0,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30713 : Forces 15 137 14 [1,3,13,10,0,6,0,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30714 : Forces 15 137 14 [1,3,0,10,13,6,0,12,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30715 : Forces 15 137 14 [1,3,0,10,0,6,13,12,8,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30716 : Forces 15 137 14 [1,3,0,10,0,6,0,12,8,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21208 : Forces 15 137 13 [1,3,0,10,0,6,0,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30713⟩, True.intro⟩, step30714⟩, True.intro⟩, step30715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21209 : Forces 15 137 13 [1,3,0,10,0,6,0,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11434 : Forces 15 137 12 [1,3,0,10,0,6,0,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step21204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21205⟩, True.intro⟩, step21206⟩, True.intro⟩, step21207⟩, step21208⟩, True.intro⟩, True.intro⟩, step21209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11435 : Forces 15 137 12 [1,3,0,10,0,6,0,0,8,0,11,9,5,2] [] Required := by
  refine priced 9998 [(93,p 0x3a729265528e626414834618830c2),(277,p 0x3a72925d524e622414834618830c2),(93,p 0x3a629255324e61e394824418820c2),(833,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5076 : Forces 15 137 11 [1,3,0,10,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11430⟩, True.intro⟩, step11431⟩, True.intro⟩, step11432⟩, step11433⟩, True.intro⟩, step11434⟩, step11435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5077 : Forces 15 137 11 [1,3,0,0,10,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step5078 : Forces 15 137 11 [1,3,0,0,0,6,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step11436 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step11437 : Forces 15 137 12 [1,3,11,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step21210 : Forces 15 137 13 [1,3,0,11,0,6,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21211 : Forces 15 137 13 [1,3,12,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21212 : Forces 15 137 13 [1,3,0,11,12,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step21213 : Forces 15 137 13 [1,3,0,11,0,6,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step30717 : Forces 15 137 14 [1,3,0,11,0,6,0,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30718 : Forces 15 137 14 [1,3,13,11,0,6,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30719 : Forces 15 137 14 [1,3,0,11,13,6,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step30720 : Forces 15 137 14 [1,3,0,11,0,6,13,10,8,12,0,9,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d22d6826414834618830c2),(667,p 0x3a5ad42d691e314824418820c2),(333,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30721 : Forces 15 137 14 [1,3,0,11,0,6,0,10,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21214 : Forces 15 137 13 [1,3,0,11,0,6,0,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30718⟩, True.intro⟩, step30719⟩, True.intro⟩, step30720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21215 : Forces 15 137 13 [1,3,0,11,0,6,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11438 : Forces 15 137 12 [1,3,0,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step21210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21211⟩, True.intro⟩, step21212⟩, True.intro⟩, step21213⟩, True.intro⟩, True.intro⟩, step21214⟩, step21215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21216 : Forces 15 137 13 [1,3,0,0,11,6,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21217 : Forces 15 137 13 [1,3,12,0,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21218 : Forces 15 137 13 [1,3,0,12,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step21219 : Forces 15 137 13 [1,3,0,0,11,6,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step21220 : Forces 15 137 13 [1,3,0,0,11,6,0,10,8,12,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21221 : Forces 15 137 13 [1,3,0,0,11,6,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 10001 [(513,p 0x1d394918a41528e612729134618830c2),(256,p 0x17294914a41320e60e728d24418820c2),(513,p 0x54a52488e730b1c318818c2),(256,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step11439 : Forces 15 137 12 [1,3,0,0,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step21216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21217⟩, step21218⟩, True.intro⟩, True.intro⟩, step21219⟩, True.intro⟩, True.intro⟩, step21220⟩, step21221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11440 : Forces 15 137 12 [1,3,0,0,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(952,p 0x3ac96a48a520528e44f24418820c2),(477,p 0x1d5cb52452903cd24418820c2),(476,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step21222 : Forces 15 137 13 [1,3,0,0,0,6,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21223 : Forces 15 137 13 [1,3,12,0,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30722 : Forces 15 137 14 [1,3,0,12,0,6,0,10,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30723 : Forces 15 137 14 [1,3,13,12,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30724 : Forces 15 137 14 [1,3,0,12,13,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30725 : Forces 15 137 14 [1,3,0,12,0,6,13,10,8,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30726 : Forces 15 137 14 [1,3,0,12,0,6,0,10,8,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step21224 : Forces 15 137 13 [1,3,0,12,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30723⟩, True.intro⟩, step30724⟩, True.intro⟩, step30725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21225 : Forces 15 137 13 [1,3,0,0,12,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step21226 : Forces 15 137 13 [1,3,0,0,0,6,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step21227 : Forces 15 137 13 [1,3,0,0,0,6,0,10,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11441 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step21222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21223⟩, step21224⟩, step21225⟩, True.intro⟩, step21226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11442 : Forces 15 137 12 [1,3,0,0,0,6,0,10,8,0,11,9,5,2] [] Required := by
  refine priced 4999 [(65,p 0x3a729239482e51cc4d134618830c2),(43,p 0x3a729231482649cc44f34618830c2),(433,p 0x2e5a9229482641cc3cd24418820c2),(368,p 0x1729492239cc34b1c318818c2),(195,p 0x162108)] ?_
  decide +kernel

theorem step5079 : Forces 15 137 11 [1,3,0,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11437⟩, step11438⟩, step11439⟩, True.intro⟩, step11440⟩, True.intro⟩, True.intro⟩, step11441⟩, step11442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11443 : Forces 15 137 12 [1,3,0,0,0,6,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa49cc44f34518828c2),(2,p 0xe96b50b5a4aa641cc3cd24418820c2),(2,p 0xb5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11444 : Forces 15 137 12 [1,3,11,0,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step21228 : Forces 15 137 13 [1,3,0,11,0,6,0,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21229 : Forces 15 137 13 [1,3,12,11,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21230 : Forces 15 137 13 [1,3,0,11,12,6,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21231 : Forces 15 137 13 [1,3,0,11,0,6,12,0,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step30727 : Forces 15 137 14 [1,3,0,11,0,6,0,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30728 : Forces 15 137 14 [1,3,13,11,0,6,0,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30729 : Forces 15 137 14 [1,3,0,11,13,6,0,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step39019 : Forces 15 137 16 [1,3,0,11,0,6,13,12,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39020 : Forces 15 137 16 [1,3,15,11,0,6,13,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39021 : Forces 15 137 16 [1,3,0,11,15,6,13,12,8,10,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb50e5a45ad034618830c2),(1,p 0x325ad424418820c2)] ?_
  decide +kernel

theorem step39022 : Forces 15 137 16 [1,3,0,11,0,6,13,12,8,10,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36213 : Forces 15 137 15 [1,3,0,11,0,6,13,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39020⟩, True.intro⟩, step39021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30730 : Forces 15 137 14 [1,3,0,11,0,6,13,12,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36213
  decide +kernel

theorem step30731 : Forces 15 137 14 [1,3,0,11,0,6,0,12,8,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21232 : Forces 15 137 13 [1,3,0,11,0,6,0,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30728⟩, True.intro⟩, step30729⟩, True.intro⟩, step30730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21233 : Forces 15 137 13 [1,3,0,11,0,6,0,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11445 : Forces 15 137 12 [1,3,0,11,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step21228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21229⟩, True.intro⟩, step21230⟩, True.intro⟩, step21231⟩, step21232⟩, True.intro⟩, True.intro⟩, step21233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11446 : Forces 15 137 12 [1,3,0,0,11,6,0,0,8,10,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step21234 : Forces 15 137 13 [1,3,0,0,0,6,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step21235 : Forces 15 137 13 [1,3,12,0,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30732 : Forces 15 137 14 [1,3,0,12,0,6,11,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30733 : Forces 15 137 14 [1,3,13,12,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30734 : Forces 15 137 14 [1,3,0,12,13,6,11,0,8,10,0,9,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step30735 : Forces 15 137 14 [1,3,0,12,0,6,11,13,8,10,0,9,5,2] [] Required := by
  refine priced 10004 [(385,p 0x74e5a872d22d6826414834618830c2),(641,p 0x3a62d42d691e314824418820c2),(512,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30736 : Forces 15 137 14 [1,3,0,12,0,6,11,0,8,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21236 : Forces 15 137 13 [1,3,0,12,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30733⟩, True.intro⟩, step30734⟩, True.intro⟩, True.intro⟩, step30735⟩, True.intro⟩, True.intro⟩, step30736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21237 : Forces 15 137 13 [1,3,0,0,12,6,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21238 : Forces 15 137 13 [1,3,0,0,0,6,11,12,8,10,0,9,5,2] [] Required := by
  refine priced 9999 [(588,p 0xe9cb50e5a45ad04cf34518828c2),(196,p 0x74c5a85ad23cd24418820c2),(981,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21239 : Forces 15 137 13 [1,3,0,0,0,6,11,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step11447 : Forces 15 137 12 [1,3,0,0,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step21234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21235⟩, step21236⟩, step21237⟩, True.intro⟩, True.intro⟩, step21238⟩, True.intro⟩, True.intro⟩, step21239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21240 : Forces 15 137 13 [1,3,0,0,0,6,0,11,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21241 : Forces 15 137 13 [1,3,12,0,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30737 : Forces 15 137 14 [1,3,0,12,0,6,0,11,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30738 : Forces 15 137 14 [1,3,13,12,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30739 : Forces 15 137 14 [1,3,0,12,13,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30740 : Forces 15 137 14 [1,3,0,12,0,6,13,11,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step30741 : Forces 15 137 14 [1,3,0,12,0,6,0,11,8,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step21242 : Forces 15 137 13 [1,3,0,12,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30738⟩, True.intro⟩, step30739⟩, True.intro⟩, step30740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21243 : Forces 15 137 13 [1,3,0,0,12,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21244 : Forces 15 137 13 [1,3,0,0,0,6,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step21245 : Forces 15 137 13 [1,3,0,0,0,6,0,11,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11448 : Forces 15 137 12 [1,3,0,0,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step21240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21241⟩, step21242⟩, step21243⟩, True.intro⟩, step21244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11449 : Forces 15 137 12 [1,3,0,0,0,6,0,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5080 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step11443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11444⟩, step11445⟩, step11446⟩, True.intro⟩, step11447⟩, step11448⟩, True.intro⟩, True.intro⟩, step11449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5081 : Forces 15 137 11 [1,3,0,0,0,6,0,0,8,0,10,9,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

theorem step2345 : Forces 15 137 10 [1,3,0,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5075⟩, step5076⟩, step5077⟩, True.intro⟩, step5078⟩, step5079⟩, True.intro⟩, step5080⟩, step5081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2346 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa49cc44f34518828c2),(2,p 0x75d2d6a2eaa641cc3cd24418820c2),(2,p 0x1d2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
