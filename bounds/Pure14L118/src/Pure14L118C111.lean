import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6306 : Forces 14 118 9 [1,0,6,0,0,4,0,0,0,7,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25268 : Forces 14 118 11 [1,8,6,0,0,4,0,0,0,7,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step25269 : Forces 14 118 11 [1,8,6,10,0,4,0,0,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step25270 : Forces 14 118 11 [1,8,6,0,10,4,0,0,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step25271 : Forces 14 118 11 [1,8,6,0,0,4,10,0,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step46902 : Forces 14 118 12 [1,8,6,0,0,4,0,10,0,7,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46903 : Forces 14 118 12 [1,8,6,11,0,4,0,10,0,7,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step46904 : Forces 14 118 12 [1,8,6,0,11,4,0,10,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step46905 : Forces 14 118 12 [1,8,6,0,0,4,11,10,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step46906 : Forces 14 118 12 [1,8,6,0,0,4,0,10,11,7,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e62678c41862083102),(555,p 0xd9ab51320e61e58841842082102)] ?_
  decide +kernel

theorem step46907 : Forces 14 118 12 [1,8,6,0,0,4,0,10,0,7,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0xa94941320e61e68841842082102),(769,p 0x2a4a504473986962106),(770,p 0x2a4a503c73986962106),(769,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step25272 : Forces 14 118 11 [1,8,6,0,0,4,0,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step46902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46903⟩, step46904⟩, True.intro⟩, step46905⟩, True.intro⟩, step46906⟩, True.intro⟩, step46907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25273 : Forces 14 118 11 [1,8,6,0,0,4,0,0,10,7,0,2,3] [] Required := by
  refine priced 9998 [(161,p 0x6cd5a86ad26d528e62678e41862083102),(121,p 0x6cd5a86ad255528e62278c41862083102),(565,p 0x6cd5a86ad255524e62268c41842082102),(201,p 0x6cd5a86ad255324e61e68c41842082102),(41,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step25274 : Forces 14 118 11 [1,8,6,0,0,4,0,0,0,7,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13321 : Forces 14 118 10 [1,8,6,0,0,4,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step25268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25269⟩, step25270⟩, True.intro⟩, step25271⟩, step25272⟩, step25273⟩, True.intro⟩, step25274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6307 : Forces 14 118 9 [1,8,6,0,0,4,0,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13321
  decide +kernel

theorem step6308 : Forces 14 118 9 [1,0,6,8,0,4,0,0,0,7,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step6309 : Forces 14 118 9 [1,0,6,0,8,4,0,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(385,p 0xd9ab51b6d528e612728f1c831a3082),(256,p 0xd9ab51b55524e610728d1883162882),(128,p 0xd9ab51555120e610728d1483122082),(385,p 0xd9ab5154d120e60e728b10830e1882)] ?_
  decide +kernel

theorem step6310 : Forces 14 118 9 [1,0,6,0,0,4,8,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0xd9ab51b54a41c520c44f1883162882),(345,p 0xd9ab51b54a41c4a0c44f1883162882),(344,p 0xd9ab51554941c420c3cb1083122082),(345,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6311 : Forces 14 118 9 [1,0,6,0,0,4,0,8,0,7,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xd9ab51b35282a51cc4d11c831a3082),(238,p 0xd9ab51b35282a51cc4cf18831a3082),(555,p 0xd9ab51529282641cc3cd1083122082),(80,p 0xd9ab51529282241cc3cd1083122082),(238,p 0xd9ab51529282241cc3cb10830e1882)] ?_
  decide +kernel

theorem step6312 : Forces 14 118 9 [1,0,6,0,0,4,0,0,8,7,0,2,3] [] Required := by
  refine priced 10004 [(127,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(506,p 0xd9ab50d5a4baa49cc44f1883162882),(380,p 0xd9ab50d5a4aaa49cc3cd1483122082),(126,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step6313 : Forces 14 118 9 [1,0,6,0,0,4,0,0,0,7,8,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2700 : Forces 14 118 8 [1,0,6,0,0,4,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step6306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6307⟩, True.intro⟩, step6308⟩, step6309⟩, True.intro⟩, step6310⟩, step6311⟩, step6312⟩, True.intro⟩, step6313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2701 : Forces 14 118 8 [1,0,6,0,0,4,0,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(366,p 0xdb6ba649cc44f1883122082),(305,p 0xdb6aa649cc44d1883122082),(183,p 0xdae9a241cc3cd1083122082),(183,p 0xdaa9a241cc3cd10830e1882),(243,p 0xdaa9a241cc34b10830e1882),(122,p 0xca69a241cc34b10830e1882),(976,p 0x2688e738b10840a1082),(366,p 0x990840b10840a1082)] ?_
  decide +kernel

theorem step2702 : Forces 14 118 8 [1,0,0,6,0,4,0,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc4472906962882),(2,p 0x36daaaa641cc3c62904922082),(2,p 0xdaa9a688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13322 : Forces 14 118 10 [1,7,0,6,0,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step13323 : Forces 14 118 10 [1,7,9,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(196,p 0xdb6daaa9273111ca40e51862883142),(327,p 0x36daaaa641cc3c62902946),(588,p 0x1b6d555320e61e3148),(327,p 0x1b6d555120e61a3148),(261,p 0x1b5554d120e61a3148),(66,p 0xaa64210)] ?_
  decide +kernel

theorem step13324 : Forces 14 118 10 [1,7,0,6,9,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(215,p 0xdb6db6a94730939449c83c618830c2),(24,p 0xdb6db2992730839441c83c618830c2),(383,p 0xdb6db2992730839441c834618830c2),(24,p 0xdb6daa992730839441c834618830c2),(143,p 0xdb6daa990730839439c834518828c2),(144,p 0x6db55344839839ca24318818c2),(287,p 0x32aa689e39cc)] ?_
  decide +kernel

theorem step13325 : Forces 14 118 10 [1,7,0,6,0,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xdb6daa4a0e250622394834518828c2),(317,p 0xdb6caa4a0e25062239482c418820c2),(159,p 0xdb6caa4a0e25061e39482c418820c2),(317,p 0xdb6aaa4a0e25061e39482c418820c2),(477,p 0xdb6aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25275 : Forces 14 118 11 [1,7,0,6,0,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25276 : Forces 14 118 11 [1,7,10,6,0,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step25277 : Forces 14 118 11 [1,7,0,6,10,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 204 [(13,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6ca4a0992730839441c834618830c2),(1,p 0x6db6ca4a0990730839439c834618830c2),(6,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step25278 : Forces 14 118 11 [1,7,0,6,0,4,10,9,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step46908 : Forces 14 118 12 [1,7,0,6,0,4,0,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46909 : Forces 14 118 12 [1,7,11,6,0,4,0,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step46910 : Forces 14 118 12 [1,7,0,6,11,4,0,9,10,0,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x36d9aa48d520a94730939449c834618830c2),(2,p 0x36d9aa48c520992730939439c834618830c2),(1,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step46911 : Forces 14 118 12 [1,7,0,6,0,4,11,9,10,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step46912 : Forces 14 118 12 [1,7,0,6,0,4,0,9,10,11,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad4356918b41528e622394834618830c2),(555,p 0x1b356a16b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step85434 : Forces 14 118 13 [1,7,0,6,0,4,0,9,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85435 : Forces 14 118 13 [1,7,12,6,0,4,0,9,10,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step85436 : Forces 14 118 13 [1,7,0,6,12,4,0,9,10,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85437 : Forces 14 118 13 [1,7,0,6,0,4,12,9,10,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85438 : Forces 14 118 13 [1,7,0,6,0,4,0,9,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46913 : Forces 14 118 12 [1,7,0,6,0,4,0,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step85434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85435⟩, True.intro⟩, step85436⟩, True.intro⟩, step85437⟩, True.intro⟩, True.intro⟩, step85438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25279 : Forces 14 118 11 [1,7,0,6,0,4,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46909⟩, True.intro⟩, step46910⟩, True.intro⟩, step46911⟩, True.intro⟩, True.intro⟩, step46912⟩, step46913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25280 : Forces 14 118 11 [1,7,0,6,0,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step46914 : Forces 14 118 12 [1,7,0,6,0,4,0,9,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step46915 : Forces 14 118 12 [1,7,11,6,0,4,0,9,0,0,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step46916 : Forces 14 118 12 [1,7,0,6,11,4,0,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46917 : Forces 14 118 12 [1,7,0,6,0,4,11,9,0,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132270 : Forces 14 118 14 [1,7,0,6,0,4,0,9,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132271 : Forces 14 118 14 [1,7,13,6,0,4,0,9,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step132272 : Forces 14 118 14 [1,7,0,6,13,4,0,9,11,0,10,2,3] [] Required := by
  refine priced 41 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1529492639cc24418818c2)] ?_
  decide +kernel

theorem step160392 : Forces 14 118 15 [1,7,0,6,0,4,13,9,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160393 : Forces 14 118 15 [1,7,14,6,0,4,13,9,11,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step160394 : Forces 14 118 15 [1,7,0,6,14,4,13,9,11,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step160395 : Forces 14 118 15 [1,7,0,6,0,4,13,9,11,14,10,2,3] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step132273 : Forces 14 118 14 [1,7,0,6,0,4,13,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step160392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160393⟩, True.intro⟩, step160394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132274 : Forces 14 118 14 [1,7,0,6,0,4,0,9,11,13,10,2,3] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step85439 : Forces 14 118 13 [1,7,0,6,0,4,0,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step132270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132271⟩, True.intro⟩, step132272⟩, True.intro⟩, step132273⟩, True.intro⟩, True.intro⟩, step132274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46918 : Forces 14 118 12 [1,7,0,6,0,4,0,9,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85439
  decide +kernel

theorem step46919 : Forces 14 118 12 [1,7,0,6,0,4,0,9,0,11,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step25281 : Forces 14 118 11 [1,7,0,6,0,4,0,9,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step46914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46915⟩, True.intro⟩, step46916⟩, True.intro⟩, step46917⟩, True.intro⟩, step46918⟩, step46919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13326 : Forces 14 118 10 [1,7,0,6,0,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25276⟩, True.intro⟩, step25277⟩, True.intro⟩, step25278⟩, True.intro⟩, step25279⟩, step25280⟩, step25281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25282 : Forces 14 118 11 [1,7,0,6,0,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step25283 : Forces 14 118 11 [1,7,10,6,0,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x6db35492a992730f1ca40c51862883142),(1111,p 0xdb6529255320e61e3148),(278,p 0xdaa52924d120e61a3148)] ?_
  decide +kernel

theorem step25284 : Forces 14 118 11 [1,7,0,6,10,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 10000 [(233,p 0x6db35492ea92730939441c834618830c2),(465,p 0x6db35492ea92730839439c834518828c2),(232,p 0x6db35492a992730839439c834518828c2),(233,p 0xd94a5133c739818c6)] ?_
  decide +kernel

theorem step25285 : Forces 14 118 11 [1,7,0,6,0,4,10,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x6db31492a4a0e25061e39482c418820c2),(715,p 0x6db29492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step46920 : Forces 14 118 12 [1,7,0,6,0,4,0,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46921 : Forces 14 118 12 [1,7,11,6,0,4,0,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step46922 : Forces 14 118 12 [1,7,0,6,11,4,0,10,9,0,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x36d9aa48d520a94730939449c834618830c2),(2,p 0x36d9aa48c520992730939439c834618830c2),(1,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step46923 : Forces 14 118 12 [1,7,0,6,0,4,11,10,9,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step46924 : Forces 14 118 12 [1,7,0,6,0,4,0,10,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step85440 : Forces 14 118 13 [1,7,0,6,0,4,0,10,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85441 : Forces 14 118 13 [1,7,12,6,0,4,0,10,9,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step85442 : Forces 14 118 13 [1,7,0,6,12,4,0,10,9,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85443 : Forces 14 118 13 [1,7,0,6,0,4,12,10,9,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85444 : Forces 14 118 13 [1,7,0,6,0,4,0,10,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46925 : Forces 14 118 12 [1,7,0,6,0,4,0,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85441⟩, True.intro⟩, step85442⟩, True.intro⟩, step85443⟩, True.intro⟩, True.intro⟩, step85444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25286 : Forces 14 118 11 [1,7,0,6,0,4,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46921⟩, True.intro⟩, step46922⟩, True.intro⟩, step46923⟩, True.intro⟩, True.intro⟩, step46924⟩, step46925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25287 : Forces 14 118 11 [1,7,0,6,0,4,0,0,9,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step46926 : Forces 14 118 12 [1,7,0,6,0,4,0,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step46927 : Forces 14 118 12 [1,7,11,6,0,4,0,0,9,0,10,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step46928 : Forces 14 118 12 [1,7,0,6,11,4,0,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46929 : Forces 14 118 12 [1,7,0,6,0,4,11,0,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132275 : Forces 14 118 14 [1,7,0,6,0,4,0,11,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132276 : Forces 14 118 14 [1,7,13,6,0,4,0,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step132277 : Forces 14 118 14 [1,7,0,6,13,4,0,11,9,0,10,2,3] [] Required := by
  refine priced 41 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1529492639cc24418818c2)] ?_
  decide +kernel

theorem step160396 : Forces 14 118 15 [1,7,0,6,0,4,13,11,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160397 : Forces 14 118 15 [1,7,14,6,0,4,13,11,9,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step160398 : Forces 14 118 15 [1,7,0,6,14,4,13,11,9,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step160399 : Forces 14 118 15 [1,7,0,6,0,4,13,11,9,14,10,2,3] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step132278 : Forces 14 118 14 [1,7,0,6,0,4,13,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step160396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160397⟩, True.intro⟩, step160398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132279 : Forces 14 118 14 [1,7,0,6,0,4,0,11,9,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85445 : Forces 14 118 13 [1,7,0,6,0,4,0,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step132275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132276⟩, True.intro⟩, step132277⟩, True.intro⟩, step132278⟩, True.intro⟩, True.intro⟩, step132279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46930 : Forces 14 118 12 [1,7,0,6,0,4,0,11,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85445
  decide +kernel

theorem step46931 : Forces 14 118 12 [1,7,0,6,0,4,0,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step25288 : Forces 14 118 11 [1,7,0,6,0,4,0,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step46926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46927⟩, True.intro⟩, step46928⟩, True.intro⟩, step46929⟩, step46930⟩, True.intro⟩, step46931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13327 : Forces 14 118 10 [1,7,0,6,0,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25283⟩, True.intro⟩, step25284⟩, True.intro⟩, step25285⟩, step25286⟩, True.intro⟩, step25287⟩, step25288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13328 : Forces 14 118 10 [1,7,0,6,0,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step13329 : Forces 14 118 10 [1,7,0,6,0,4,0,0,0,0,9,2,3] [] Required := by
  refine priced 9999 [(104,p 0x6db6d524e626414834618830c2),(52,p 0x6db55324e622394834518828c2),(417,p 0x6db55324e61e39482c418820c2),(885,p 0x6d54d120e61e314824418820c2),(521,p 0x1344739c294a),(1146,p 0x264210)] ?_
  decide +kernel

theorem step6314 : Forces 14 118 9 [1,7,0,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13323⟩, True.intro⟩, step13324⟩, True.intro⟩, step13325⟩, step13326⟩, step13327⟩, step13328⟩, step13329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2703 : Forces 14 118 8 [1,7,0,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6314
  decide +kernel

theorem step2704 : Forces 14 118 8 [1,0,7,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db5d524e622394818a3162882),(288,p 0x1b6d555320e61e314814a3122082),(385,p 0xdb6aaa990730f18a4122082),(288,p 0xdaaaa688e730d14a4122082),(96,p 0x36aa69a239cc18a50e1882)] ?_
  decide +kernel

theorem step2705 : Forces 14 118 8 [1,0,0,6,7,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db6d524e612728839079a3082),(233,p 0x1b6db5d524e61072883906962882),(407,p 0x1b6db5d524e61072873906962882),(73,p 0x1b6db55320e61072873906962882),(160,p 0x1b6d755320e61072873905962882),(73,p 0x1b6d755320e60e72873905962882),(102,p 0x1b5534c839c48a1082),(58,p 0x6ad64d120e70a1082),(102,p 0x6ad64d11ce70a1082)] ?_
  decide +kernel

theorem step2706 : Forces 14 118 8 [1,0,0,6,0,4,7,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x1b6db5ca41c4a0c4472906962882),(454,p 0x1b6d554941c4a0c3c72904922082),(455,p 0x1b6d54c941c420c3c62904922082)] ?_
  decide +kernel

theorem step2707 : Forces 14 118 8 [1,0,0,6,0,4,0,7,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x1b6db35282a49cc4c829069a3082),(416,p 0x1b6d529282649cc3c62904922082),(417,p 0x1b6d525282641cc3462904922082)] ?_
  decide +kernel

theorem step2708 : Forces 14 118 8 [1,0,0,6,0,4,0,0,7,0,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x1b6cc524aa649cc3c72906922082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step2709 : Forces 14 118 8 [1,0,0,6,0,4,0,0,0,7,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa49cc4472906962882),(1,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step2710 : Forces 14 118 8 [1,0,0,6,0,4,0,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(366,p 0xdb6ba649cc4472906922082),(305,p 0xdb6aa649cc4462906922082),(183,p 0xdae9a241cc3c62904922082),(183,p 0xdaa9a241cc3c629048e1882),(243,p 0xdaa9a241cc34529048e1882),(122,p 0xca69a241cc34529048e1882),(976,p 0x2688e738529438a1082),(366,p 0x990840529438a1082)] ?_
  decide +kernel

theorem step1403 : Forces 14 118 7 [1,0,0,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2703⟩, step2704⟩, True.intro⟩, step2705⟩, True.intro⟩, step2706⟩, step2707⟩, step2708⟩, step2709⟩, step2710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1404 : Forces 14 118 7 [1,0,0,0,6,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(303,p 0x36db6daa51cc24e52279a3082),(152,p 0x36db6daa49cc24e51e69a3082),(151,p 0x36db6baa49cc24e51e69a3082),(303,p 0x36daa9a241cc1ce51a48e1882),(303,p 0x1b55344f1ce61238e1882),(303,p 0x1755344739c38a1082)] ?_
  decide +kernel

theorem step2711 : Forces 14 118 8 [1,0,0,0,0,4,6,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94838941889e6962882),(2,p 0x36daaa92838841879a4922082),(2,p 0x1b5534c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13330 : Forces 14 118 10 [1,7,0,0,0,4,6,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step13331 : Forces 14 118 10 [1,7,9,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(175,p 0xdb6daa520e29062678e41862083102),(995,p 0xdb6aa64a0e21061e68841842082102),(760,p 0x36aaa99083884187922106),(58,p 0x1b55321081a2108),(1521,p 0x2a4a52),(58,p 0x4a52)] ?_
  decide +kernel

theorem step13332 : Forces 14 118 10 [1,7,0,9,0,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xdb6daa4a0e250622394834518828c2),(317,p 0xdb6caa4a0e25062239482c418820c2),(159,p 0xdb6caa4a0e25061e39482c418820c2),(317,p 0xdb6aaa4a0e25061e39482c418820c2),(477,p 0xdb6aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13333 : Forces 14 118 10 [1,7,0,0,9,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(217,p 0xdb6db2520e29061282913c618830c2),(435,p 0xdb6daa520e250612828f34518828c2),(218,p 0x6db553210710830d24318818c2),(217,p 0x6d9553210710830d1c318818c2),(435,p 0x36aaa89083891c318818c2)] ?_
  decide +kernel

theorem step13334 : Forces 14 118 10 [1,7,0,0,0,4,6,9,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step46932 : Forces 14 118 12 [1,7,0,0,0,4,6,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step85446 : Forces 14 118 13 [1,7,11,0,0,4,6,0,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85447 : Forces 14 118 13 [1,7,11,12,0,4,6,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(133,p 0x36d9aa49529071483131ca40e51862883142),(400,p 0xdb66a9254a41c4a0c4472903146),(134,p 0xdb66a9254941c4a0c3c72903146),(666,p 0x6db2949264a0e25061e3148)] ?_
  decide +kernel

theorem step85448 : Forces 14 118 13 [1,7,11,0,12,4,6,0,9,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0xdaa52924c841c2108),(1,p 0x3652944c841c2108),(2,p 0xd94a5084202108)] ?_
  decide +kernel

theorem step85449 : Forces 14 118 13 [1,7,11,0,0,4,6,12,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step85450 : Forces 14 118 13 [1,7,11,0,0,4,6,0,9,12,0,2,3] [] Required := by
  refine priced 10002 [(93,p 0x366ad435692a520e29062688e41862083102),(370,p 0x366ad435692a520e29062278c41842082102),(648,p 0x366ad435692a4a0e25062278a41842082102)] ?_
  decide +kernel

theorem step85451 : Forces 14 118 13 [1,7,11,0,0,4,6,0,9,0,12,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x1b3149264a0e25061e68841842082102),(556,p 0x14a51321071a2108),(1666,p 0x529421081a2108)] ?_
  decide +kernel

theorem step46933 : Forces 14 118 12 [1,7,11,0,0,4,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85447⟩, step85448⟩, True.intro⟩, True.intro⟩, step85449⟩, True.intro⟩, step85450⟩, step85451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46934 : Forces 14 118 12 [1,7,0,11,0,4,6,0,9,0,0,2,3] [] Required := by
  refine priced 9998 [(104,p 0x6db35492a520e29062641483c618830c2),(104,p 0x6db35492a520e290622394834518828c2),(104,p 0x6db31492a520e250622394834418820c2),(521,p 0x6db31492a4a0e25061e39482c418820c2),(521,p 0x6db2949264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step46935 : Forces 14 118 12 [1,7,0,0,11,4,6,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(201,p 0x6db35492a520e29061282913c718838c2),(80,p 0x6db35492a520e290612828f34518828c2),(643,p 0x6db35492a4a0e250610828f2c418820c2),(334,p 0x36a94a49321071083091c318818c2),(228,p 0x6d529491084091c318818c2)] ?_
  decide +kernel

theorem step46936 : Forces 14 118 12 [1,7,0,0,0,4,6,11,9,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x36d94a48a520528e44f24418820c2),(666,p 0x1b6ca52452903cd24418820c2),(667,p 0xdaa52923c91c318818c2)] ?_
  decide +kernel

theorem step46937 : Forces 14 118 12 [1,7,0,0,0,4,6,0,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step46938 : Forces 14 118 12 [1,7,0,0,0,4,6,0,9,0,11,2,3] [] Required := by
  refine priced 10001 [(263,p 0x366a9254941c4a0c44f34418820c2),(526,p 0x366a9254941c4a0c44f24418820c2),(264,p 0x3662924c941c4a0c44f24418820c2),(394,p 0x294a26420e3491c318818c2),(658,p 0xa52842103491c318818c2)] ?_
  decide +kernel

theorem step25289 : Forces 14 118 11 [1,7,0,0,0,4,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46933⟩, step46934⟩, step46935⟩, True.intro⟩, True.intro⟩, step46936⟩, True.intro⟩, step46937⟩, step46938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13335 : Forces 14 118 10 [1,7,0,0,0,4,6,0,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step25289
  decide +kernel

theorem step13336 : Forces 14 118 10 [1,7,0,0,0,4,6,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(357,p 0xd9ab51b54a41c520c44f34518828c2),(119,p 0xd9ab51b54a41c4a0c44f34418820c2),(357,p 0xd9ab51954a41c4a0c44f2c418820c2),(238,p 0xd9ab5154c941c420c3cd24418820c2),(239,p 0xd9ab5154c841c420c3cb24318818c2),(595,p 0x18c6)] ?_
  decide +kernel

theorem step13337 : Forces 14 118 10 [1,7,0,0,0,4,6,0,0,0,9,2,3] [] Required := by
  refine priced 10002 [(870,p 0x6db54941c4a0c44f2c418820c2),(434,p 0x6554c841c420c3cd24418820c2),(435,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step6315 : Forces 14 118 9 [1,7,0,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13331⟩, step13332⟩, step13333⟩, True.intro⟩, True.intro⟩, step13334⟩, step13335⟩, step13336⟩, step13337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2712 : Forces 14 118 8 [1,7,0,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6315
  decide +kernel

theorem step2713 : Forces 14 118 8 [1,0,7,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(503,p 0x1b6db54a41c520c44f1c83162882),(67,p 0x1b6db54a41c4a0c44f1883122082),(336,p 0x1b6d54c941c420c3cb1083122082),(336,p 0x1b5d54c841c420c3c910830e1882),(335,p 0xdaaaa6420e34910830e1882),(168,p 0xdaaaa2420e34910830e1882),(101,p 0x1525290a1082)] ?_
  decide +kernel

theorem step2714 : Forces 14 118 8 [1,0,0,7,0,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x1b6db5ca41c4a0c4472906962882),(454,p 0x1b6d554941c4a0c3c72904922082),(455,p 0x1b6d54c941c420c3c62904922082)] ?_
  decide +kernel

theorem step2715 : Forces 14 118 8 [1,0,0,0,7,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(31,p 0x1b6db54a41c520c25052279a3082),(719,p 0x1b6db54a41c4a0c25051e6962882),(313,p 0x1b6d54c841c420c21051a48e1882),(124,p 0x6d755321071238e1882),(126,p 0x6d755121071238e1882),(124,p 0x6d54d121071238e1882),(32,p 0x5494a438a1082)] ?_
  decide +kernel

theorem step2716 : Forces 14 118 8 [1,0,0,0,0,4,6,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(85,p 0x1b6db35281a938d498daa9a64882),(86,p 0x1b6db35281a938d498aaa8a24082),(940,p 0xdb6a94940949c79a4922082),(342,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step2717 : Forces 14 118 8 [1,0,0,0,0,4,6,0,7,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524a94838941889e6922082),(454,p 0x1b6cd524a92838941889e6922082),(227,p 0x1b64a524992838941879a4922082),(228,p 0x1b54a524990838841879248e1882),(454,p 0x38a1082)] ?_
  decide +kernel

theorem step2718 : Forces 14 118 8 [1,0,0,0,0,4,6,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(235,p 0x1b356a36a94838941889e6922082),(589,p 0x1b356a32a94838941889e6922082),(117,p 0x1b356a32a92838941889e6922082),(59,p 0x1b356a32a92838941879a4922082),(59,p 0x1b356a2aa92838841879a4922082),(59,p 0x1b356a2aa9283884187964922082),(176,p 0x1b356a2a890838841879648e1882),(706,p 0x38a1082)] ?_
  decide +kernel

theorem step2719 : Forces 14 118 8 [1,0,0,0,0,4,6,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(238,p 0xdb6a94838941889e5962882),(238,p 0xdb6a94838941889e5922082),(476,p 0xdae992838841879a5922082),(477,p 0x6d54c941c79648e1882),(476,p 0x1344841c59238a1082),(476,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step1405 : Forces 14 118 7 [1,0,0,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2712⟩, step2713⟩, step2714⟩, step2715⟩, True.intro⟩, True.intro⟩, step2716⟩, step2717⟩, step2718⟩, step2719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2720 : Forces 14 118 8 [1,0,0,0,0,4,0,6,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5054939889e6962882),(2,p 0x36daa52504c839879a4922082),(2,p 0x36aa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
