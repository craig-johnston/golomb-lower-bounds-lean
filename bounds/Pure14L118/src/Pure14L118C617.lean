import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9278 : Forces 14 118 9 [1,0,7,0,0,3,0,5,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34766 : Forces 14 118 11 [1,8,7,0,0,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34767 : Forces 14 118 11 [1,8,7,10,0,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(270,p 0x6db6cd4a0a94731320a40c51862883142),(406,p 0xdb6a94941320e61a3148),(135,p 0xdb2a94941320e61a3148),(405,p 0xdb2a94941120e61a3148),(541,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step66248 : Forces 14 118 12 [1,8,7,0,10,3,0,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step66249 : Forces 14 118 12 [1,8,7,11,10,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step66250 : Forces 14 118 12 [1,8,7,0,10,3,11,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step66251 : Forces 14 118 12 [1,8,7,0,10,3,0,5,11,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step112881 : Forces 14 118 13 [1,8,7,0,10,3,0,5,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112882 : Forces 14 118 13 [1,8,7,12,10,3,0,5,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112883 : Forces 14 118 13 [1,8,7,0,10,3,12,5,0,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step112884 : Forces 14 118 13 [1,8,7,0,10,3,0,5,12,11,0,4,2] [] Required := by
  refine priced 10005 [(758,p 0x1b356a1ab48d5a0a94730939478c41862083102),(151,p 0x365ad43c73982108),(303,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step112885 : Forces 14 118 13 [1,8,7,0,10,3,0,5,0,11,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step66252 : Forces 14 118 12 [1,8,7,0,10,3,0,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112882⟩, True.intro⟩, True.intro⟩, step112883⟩, True.intro⟩, step112884⟩, True.intro⟩, step112885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66253 : Forces 14 118 12 [1,8,7,0,10,3,0,5,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34768 : Forces 14 118 11 [1,8,7,0,10,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step66248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66249⟩, True.intro⟩, True.intro⟩, step66250⟩, True.intro⟩, step66251⟩, step66252⟩, step66253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34769 : Forces 14 118 11 [1,8,7,0,0,3,10,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step34770 : Forces 14 118 11 [1,8,7,0,0,3,0,5,10,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step66254 : Forces 14 118 12 [1,8,7,0,0,3,0,5,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66255 : Forces 14 118 12 [1,8,7,11,0,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 4999 [(185,p 0x366ad46cd4a0a9473111ca40c51862883142),(93,p 0xd9ab51529282649cc4462903146),(370,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step112886 : Forces 14 118 13 [1,8,7,0,11,3,0,5,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112887 : Forces 14 118 13 [1,8,7,12,11,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112888 : Forces 14 118 13 [1,8,7,0,11,3,12,5,0,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step112889 : Forces 14 118 13 [1,8,7,0,11,3,0,5,12,10,0,4,2] [] Required := by
  refine priced 10005 [(758,p 0x1b356a1ab48d5a0a94730939478c41862083102),(151,p 0x365ad43c73982108),(303,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step112890 : Forces 14 118 13 [1,8,7,0,11,3,0,5,0,10,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step66256 : Forces 14 118 12 [1,8,7,0,11,3,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112887⟩, True.intro⟩, True.intro⟩, step112888⟩, True.intro⟩, step112889⟩, True.intro⟩, step112890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66257 : Forces 14 118 12 [1,8,7,0,0,3,11,5,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step66258 : Forces 14 118 12 [1,8,7,0,0,3,0,5,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step66259 : Forces 14 118 12 [1,8,7,0,0,3,0,5,0,10,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34771 : Forces 14 118 11 [1,8,7,0,0,3,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step66254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66255⟩, step66256⟩, True.intro⟩, step66257⟩, True.intro⟩, step66258⟩, True.intro⟩, step66259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34772 : Forces 14 118 11 [1,8,7,0,0,3,0,5,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step18465 : Forces 14 118 10 [1,8,7,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34767⟩, step34768⟩, True.intro⟩, step34769⟩, True.intro⟩, step34770⟩, step34771⟩, step34772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9279 : Forces 14 118 9 [1,8,7,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18465
  decide +kernel

theorem step9280 : Forces 14 118 9 [1,0,7,8,0,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(342,p 0xdb6d96941524e622394818a3162882),(103,p 0xdb6b94941320e61e314818a3122082),(308,p 0xdb6a94941320e61e314818a3122082),(274,p 0x6db54a4a0990730f18a4122082),(103,p 0x6db54a4a0990730d18a4122082),(206,p 0x6d754a4a0990730d18a4122082),(102,p 0x6d754a4a0890730d18a4122082),(172,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step9281 : Forces 14 118 9 [1,0,7,0,8,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10004 [(185,p 0xdb6d9a941528e61272911c831a3082),(371,p 0xdb6d9a941524e612729118831a3082),(370,p 0xdb6a94941120e610728d14830e1882),(185,p 0x1b55325282239cc10840e1882),(185,p 0xdaa4a521ce70e1882)] ?_
  decide +kernel

theorem step9282 : Forces 14 118 9 [1,0,7,0,0,3,8,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(191,p 0xdb6d9a940d49c624c5532483224082),(875,p 0x6db54a4a04a4e3cd1083122082),(27,p 0x6d55494a04a4e34910830e1882),(464,p 0xdaa992940d10840e1882),(28,p 0xbaa992940d10840e1882)] ?_
  decide +kernel

theorem step9283 : Forces 14 118 9 [1,0,7,0,0,3,0,5,8,0,0,4,2] [] Required := by
  refine priced 10002 [(497,p 0xdb66a9235482a51cc4cf18831a3082),(228,p 0xdb65a9229482649cc34d1883122082),(20,p 0x6d729492241cc34d1483122082),(601,p 0x6d529492241cc34910830e1882),(186,p 0x6ca52839ce34910830e1882)] ?_
  decide +kernel

theorem step9284 : Forces 14 118 9 [1,0,7,0,0,3,0,5,0,8,0,4,2] [] Required := by
  refine priced 10000 [(339,p 0xd9ab51b35282a51cc4d118831a3082),(339,p 0xd9ab51729282649cc44d1883122082),(169,p 0xd9ab51529282641cc3cd1083122082),(170,p 0xd9ab51529282241cc3cd1083122082),(254,p 0xd9ab51529282241cc34910830e1882)] ?_
  decide +kernel

theorem step9285 : Forces 14 118 9 [1,0,7,0,0,3,0,5,0,0,8,4,2] [] Required := by
  refine priced 10005 [(461,p 0x6db35282649cc44f18831a3082),(197,p 0x6db31282649cc44d1883122082),(66,p 0x6d729282641cc44d1883122082),(444,p 0x65325282241cc34910830e1882),(510,p 0x55325282241cc34910830e1882)] ?_
  decide +kernel

theorem step3875 : Forces 14 118 8 [1,0,7,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9279⟩, True.intro⟩, step9280⟩, step9281⟩, True.intro⟩, step9282⟩, True.intro⟩, step9283⟩, step9284⟩, step9285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9286 : Forces 14 118 9 [1,0,0,7,0,3,0,5,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34773 : Forces 14 118 11 [1,8,0,7,0,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34774 : Forces 14 118 11 [1,8,10,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(270,p 0x6db6cd4a0a94731320a40c51862883142),(406,p 0xdb6a94941320e61a3148),(135,p 0xdb2a94941320e61a3148),(405,p 0xdb2a94941120e61a3148),(541,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34775 : Forces 14 118 11 [1,8,0,7,10,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x6db6cd4a0a94730939449c834618830c2),(521,p 0x6db6cb4a0992730839441c834618830c2),(209,p 0x6db5ca4a0992730839439c824418820c2)] ?_
  decide +kernel

theorem step34776 : Forces 14 118 11 [1,8,0,7,0,3,10,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(58,p 0x6db6cb4a0524e29262649483c718838c2),(527,p 0x6db5ca4a04a4e252622394824418820c2),(117,p 0x6db54a4a04a4e252622394824418820c2),(760,p 0x36daa525025271e314824418820c2),(117,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step34777 : Forces 14 118 11 [1,8,0,7,0,3,0,5,10,0,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x6db35491aa41528e626414834618830c2),(1,p 0x6db2d4914a41324e61a314824418820c2),(1,p 0x6d7294914a41320e61a314824418820c2),(1,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step34778 : Forces 14 118 11 [1,8,0,7,0,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step66260 : Forces 14 118 12 [1,8,0,7,0,3,0,5,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step66261 : Forces 14 118 12 [1,8,11,7,0,3,0,5,0,0,10,4,2] [] Required := by
  refine priced 10000 [(833,p 0x36a94941120e61a3148),(1667,p 0x2ea92941120e61a3148)] ?_
  decide +kernel

theorem step66262 : Forces 14 118 12 [1,8,0,7,11,3,0,5,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step66263 : Forces 14 118 12 [1,8,0,7,0,3,11,5,0,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step66264 : Forces 14 118 12 [1,8,0,7,0,3,0,5,11,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step66265 : Forces 14 118 12 [1,8,0,7,0,3,0,5,0,11,10,4,2] [] Required := by
  refine priced 9996 [(333,p 0xd9a941528e626414834618830c2),(334,p 0xb94941320e61e314824418820c2),(333,p 0xa94941320e61e314824418820c2),(333,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34779 : Forces 14 118 11 [1,8,0,7,0,3,0,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step66260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66261⟩, True.intro⟩, step66262⟩, True.intro⟩, step66263⟩, True.intro⟩, step66264⟩, step66265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18466 : Forces 14 118 10 [1,8,0,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34774⟩, True.intro⟩, step34775⟩, True.intro⟩, step34776⟩, True.intro⟩, step34777⟩, step34778⟩, step34779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9287 : Forces 14 118 9 [1,8,0,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18466
  decide +kernel

theorem step9288 : Forces 14 118 9 [1,0,8,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(342,p 0xdb6d96941524e622394818a3162882),(103,p 0xdb6b94941320e61e314818a3122082),(308,p 0xdb6a94941320e61e314818a3122082),(274,p 0x6db54a4a0990730f18a4122082),(103,p 0x6db54a4a0990730d18a4122082),(206,p 0x6d754a4a0990730d18a4122082),(102,p 0x6d754a4a0890730d18a4122082),(172,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step9289 : Forces 14 118 9 [1,0,0,7,8,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 23 [(1,p 0xdb6d96941524e612728839079a3082),(1,p 0xdb6d96941524e61072873906962882)] ?_
  decide +kernel

theorem step9290 : Forces 14 118 9 [1,0,0,7,0,3,8,5,0,0,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xdb6b94940949c4a4c4472904922082)] ?_
  decide +kernel

theorem step9291 : Forces 14 118 9 [1,0,0,7,0,3,0,5,8,0,0,4,2] [] Required := by
  refine priced 10000 [(217,p 0xdb66a9235482a51cc4c929079a3082),(218,p 0xdb66a922d482a49cc4472906962882),(652,p 0xdb65a9229482649cc3c62905922082),(435,p 0xb5ac38a1082),(217,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step9292 : Forces 14 118 9 [1,0,0,7,0,3,0,5,0,8,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a49cc4472906962882),(1,p 0xd9ab51529282641cc3c62904922082)] ?_
  decide +kernel

theorem step9293 : Forces 14 118 9 [1,0,0,7,0,3,0,5,0,0,8,4,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35282a49cc4c829069a3082),(416,p 0x6d529282649cc3c62904922082),(417,p 0x6d525282641cc3462904922082)] ?_
  decide +kernel

theorem step3876 : Forces 14 118 8 [1,0,0,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9287⟩, step9288⟩, True.intro⟩, step9289⟩, True.intro⟩, step9290⟩, True.intro⟩, step9291⟩, step9292⟩, step9293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3877 : Forces 14 118 8 [1,0,0,0,7,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 9997 [(146,p 0x1b6db35282a51cc28e52279a3082),(437,p 0x1b6db35282649cc24e52269a3082),(21,p 0x1b6d529282241cc20e51a6922082),(261,p 0x1b6d529282241cc20e51a48e1882),(20,p 0x1b6d525282241cc20e51a48e1882),(396,p 0xdaa99294111ce61238e1882),(375,p 0xa52838a1082)] ?_
  decide +kernel

theorem step3878 : Forces 14 118 8 [1,0,0,0,0,3,7,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(85,p 0x1b6db35281a938d498daa9a64882),(86,p 0x1b6db35281a938d498aaa8a24082),(940,p 0xdb6a94940949c79a4922082),(342,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step3879 : Forces 14 118 8 [1,0,0,0,0,3,0,5,7,0,0,4,2] [] Required := by
  refine priced 9999 [(276,p 0x1b6cd5246a9054a3989a269a3082),(277,p 0x1b6cd5246a9054a39899e69a3082),(230,p 0x1b6cb52452904c939879a4922082),(231,p 0xdaa529244839869248e1882),(184,p 0x36529444739869238e1882),(507,p 0x2d6b1238a1082)] ?_
  decide +kernel

theorem step3880 : Forces 14 118 8 [1,0,0,0,0,3,0,5,0,7,0,4,2] [] Required := by
  refine priced 10004 [(388,p 0x1b356a366a5054a3989a269a3082),(38,p 0x1b356a2a52504c839889a4922082),(543,p 0x1b356a2a52504c839879a4922082),(39,p 0x1b356a2a52504c839879a48e1882),(116,p 0x1b356a2a525044839879a48e1882),(155,p 0x1b356a2a525044839869648e1882),(620,p 0x38a1082)] ?_
  decide +kernel

theorem step9294 : Forces 14 118 9 [1,0,0,0,0,3,0,5,0,0,7,4,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5054939889e6962882),(2,p 0xdaa52504c839879a4922082),(2,p 0xaa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34780 : Forces 14 118 11 [1,8,0,0,0,3,0,5,0,0,7,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34781 : Forces 14 118 11 [1,8,10,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step112891 : Forces 14 118 13 [1,8,0,10,0,3,0,5,0,0,7,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step112892 : Forces 14 118 13 [1,8,12,10,0,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a92941120e61a3148),(833,p 0x2e992941120e61a3148)] ?_
  decide +kernel

theorem step112893 : Forces 14 118 13 [1,8,0,10,12,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 10001 [(478,p 0x1b6cd4a0a92730939441c834618830c2),(192,p 0x1b6cb4a0992730839439c834618830c2),(239,p 0xdaa4a5044839839ca24318818c2),(335,p 0x5d325282241cc1c318818c2)] ?_
  decide +kernel

theorem step112894 : Forces 14 118 13 [1,8,0,10,0,3,12,5,0,0,7,4,2] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e314824418820c2),(1428,p 0x2a992940629418c6)] ?_
  decide +kernel

theorem step168109 : Forces 14 118 15 [1,8,0,10,0,3,0,5,12,0,7,4,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step177650 : Forces 14 118 16 [1,8,14,10,0,3,0,5,12,0,7,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step183254 : Forces 14 118 17 [1,8,14,10,15,3,0,5,12,0,7,4,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step183255 : Forces 14 118 17 [1,8,14,10,15,3,16,5,12,0,7,4,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step183256 : Forces 14 118 17 [1,8,14,10,15,3,0,5,12,16,7,4,2] [] Required := by
  refine collision 0 3 9 11 23 ?_
  decide +kernel

theorem step177651 : Forces 14 118 16 [1,8,14,10,15,3,0,5,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step183254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183255⟩, True.intro⟩, True.intro⟩, step183256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177652 : Forces 14 118 16 [1,8,14,10,0,3,15,5,12,0,7,4,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step177653 : Forces 14 118 16 [1,8,14,10,0,3,0,5,12,15,7,4,2] [] Required := by
  refine collision 1 3 9 11 22 ?_
  decide +kernel

theorem step168110 : Forces 14 118 15 [1,8,14,10,0,3,0,5,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step177650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177651⟩, True.intro⟩, step177652⟩, True.intro⟩, True.intro⟩, step177653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168111 : Forces 14 118 15 [1,8,0,10,14,3,0,5,12,0,7,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step168112 : Forces 14 118 15 [1,8,0,10,0,3,14,5,12,0,7,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168113 : Forces 14 118 15 [1,8,0,10,0,3,0,5,12,14,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step150337 : Forces 14 118 14 [1,8,0,10,0,3,0,5,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step168109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168110⟩, True.intro⟩, step168111⟩, True.intro⟩, step168112⟩, True.intro⟩, True.intro⟩, step168113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112895 : Forces 14 118 13 [1,8,0,10,0,3,0,5,12,0,7,4,2] [] Required := by
  refine advance 10 13 ?_ step150337
  decide +kernel

theorem step112896 : Forces 14 118 13 [1,8,0,10,0,3,0,5,0,12,7,4,2] [] Required := by
  refine priced 40 [(2,p 0xb94941320e61e314824418820c2),(2,p 0xb94941320e61e314824318818c2),(1,p 0xa94941120e61a314824318818c2),(4,p 0xa9294111ce61a314824318818c2)] ?_
  decide +kernel

theorem step66266 : Forces 14 118 12 [1,8,0,10,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step112891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112892⟩, True.intro⟩, step112893⟩, True.intro⟩, step112894⟩, True.intro⟩, step112895⟩, step112896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34782 : Forces 14 118 11 [1,8,0,10,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 10 12 ?_ step66266
  decide +kernel

theorem step34783 : Forces 14 118 11 [1,8,0,0,10,3,0,5,0,0,7,4,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step34784 : Forces 14 118 11 [1,8,0,0,0,3,10,5,0,0,7,4,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step34785 : Forces 14 118 11 [1,8,0,0,0,3,0,5,10,0,7,4,2] [] Required := by
  refine priced 11 [(1,p 0x366a922d482649cc44d2c418820c2),(1,p 0x529444739869218c6),(2,p 0x59218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step34786 : Forces 14 118 11 [1,8,0,0,0,3,0,5,0,10,7,4,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18467 : Forces 14 118 10 [1,8,0,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step34780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34781⟩, step34782⟩, step34783⟩, True.intro⟩, step34784⟩, True.intro⟩, step34785⟩, step34786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9295 : Forces 14 118 9 [1,8,0,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step18467
  decide +kernel

theorem step9296 : Forces 14 118 9 [1,0,8,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 10005 [(461,p 0x6db35282649cc44f18831a3082),(197,p 0x6db31282649cc44d1883122082),(66,p 0x6d729282641cc44d1883122082),(444,p 0x65325282241cc34910830e1882),(510,p 0x55325282241cc34910830e1882)] ?_
  decide +kernel

theorem step18468 : Forces 14 118 10 [1,0,0,8,0,3,0,5,0,0,7,4,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step112897 : Forces 14 118 13 [1,9,0,8,0,3,0,5,0,0,7,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step112898 : Forces 14 118 13 [1,9,12,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a92941120e61a3148),(833,p 0x2e992941120e61a3148)] ?_
  decide +kernel

theorem step112899 : Forces 14 118 13 [1,9,0,8,12,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 10001 [(478,p 0x1b6cd4a0a92730939441c834618830c2),(192,p 0x1b6cb4a0992730839439c834618830c2),(239,p 0xdaa4a5044839839ca24318818c2),(335,p 0x5d325282241cc1c318818c2)] ?_
  decide +kernel

theorem step112900 : Forces 14 118 13 [1,9,0,8,0,3,12,5,0,0,7,4,2] [] Required := by
  refine priced 10002 [(833,p 0x1b54a4a04a4e252622394824418820c2),(834,p 0xdaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step168114 : Forces 14 118 15 [1,9,0,8,0,3,0,5,12,0,7,4,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step177654 : Forces 14 118 16 [1,9,14,8,0,3,0,5,12,0,7,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step177655 : Forces 14 118 16 [1,9,14,8,15,3,0,5,12,0,7,4,2] [] Required := by
  refine collision 1 3 3 5 23 ?_
  decide +kernel

theorem step177656 : Forces 14 118 16 [1,9,14,8,0,3,15,5,12,0,7,4,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step177657 : Forces 14 118 16 [1,9,14,8,0,3,0,5,12,15,7,4,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step168115 : Forces 14 118 15 [1,9,14,8,0,3,0,5,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step177654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177655⟩, True.intro⟩, step177656⟩, True.intro⟩, True.intro⟩, step177657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168116 : Forces 14 118 15 [1,9,0,8,14,3,0,5,12,0,7,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step168117 : Forces 14 118 15 [1,9,0,8,0,3,14,5,12,0,7,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168118 : Forces 14 118 15 [1,9,0,8,0,3,0,5,12,14,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step150338 : Forces 14 118 14 [1,9,0,8,0,3,0,5,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step168114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168115⟩, True.intro⟩, step168116⟩, True.intro⟩, step168117⟩, True.intro⟩, True.intro⟩, step168118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112901 : Forces 14 118 13 [1,9,0,8,0,3,0,5,12,0,7,4,2] [] Required := by
  refine advance 10 13 ?_ step150338
  decide +kernel

theorem step112902 : Forces 14 118 13 [1,9,0,8,0,3,0,5,0,12,7,4,2] [] Required := by
  refine priced 40 [(2,p 0xb94941320e61e314824418820c2),(2,p 0xb94941320e61e314824318818c2),(1,p 0xa94941120e61a314824318818c2),(4,p 0xa9294111ce61a314824318818c2)] ?_
  decide +kernel

theorem step66267 : Forces 14 118 12 [1,9,0,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step112897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112898⟩, True.intro⟩, step112899⟩, True.intro⟩, step112900⟩, True.intro⟩, step112901⟩, step112902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34787 : Forces 14 118 11 [1,9,0,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 10 12 ?_ step66267
  decide +kernel

theorem step18469 : Forces 14 118 10 [1,9,0,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step34787
  decide +kernel

theorem step18470 : Forces 14 118 10 [1,0,9,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 9998 [(169,p 0x36d96941324e622314818a3122082),(339,p 0x36b94941324e622314818a3122082),(170,p 0x36b94941324e61e314818a3122082),(593,p 0x36b94941320e61a314818a3122082),(593,p 0x55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step18471 : Forces 14 118 10 [1,0,0,8,9,3,0,5,0,0,7,4,2] [] Required := by
  refine priced 10000 [(233,p 0x36d96941524e610728839079a3082),(465,p 0x36d96941524e61072873906962882),(232,p 0x36d96941324e61072873906962882),(1047,p 0xa1082)] ?_
  decide +kernel

theorem step18472 : Forces 14 118 10 [1,0,0,8,0,3,9,5,0,0,7,4,2] [] Required := by
  refine priced 10000 [(230,p 0x36d9a940d49c6a4c5492908a24082),(804,p 0x1b54a4a04a4e3c62904922082),(345,p 0x2a992940629438e1882),(288,p 0xa1082)] ?_
  decide +kernel

theorem step18473 : Forces 14 118 10 [1,0,0,8,0,3,0,5,9,0,7,4,2] [] Required := by
  refine priced 10001 [(465,p 0x366a9235482a49cc4c829069a3082),(543,p 0x365a9229482649cc3c62904922082),(155,p 0xa528890730629448a1082),(853,p 0x38a1082),(38,p 0xa1082)] ?_
  decide +kernel

theorem step18474 : Forces 14 118 10 [1,0,0,8,0,3,0,5,0,9,7,4,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step9297 : Forces 14 118 9 [1,0,0,8,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step18468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18469⟩, step18470⟩, True.intro⟩, step18471⟩, True.intro⟩, step18472⟩, True.intro⟩, step18473⟩, step18474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9298 : Forces 14 118 9 [1,0,0,0,8,3,0,5,0,0,7,4,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step9299 : Forces 14 118 9 [1,0,0,0,0,3,8,5,0,0,7,4,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step9300 : Forces 14 118 9 [1,0,0,0,0,3,0,5,8,0,7,4,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step9301 : Forces 14 118 9 [1,0,0,0,0,3,0,5,0,8,7,4,2] [] Required := by
  refine priced 10003 [(325,p 0x366a504c939889a6922082),(1169,p 0x2a52504c839879a4922082),(129,p 0x264a5044739869238e1882),(260,p 0x10840a1082)] ?_
  decide +kernel

theorem step3881 : Forces 14 118 8 [1,0,0,0,0,3,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step9294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9295⟩, step9296⟩, step9297⟩, step9298⟩, True.intro⟩, step9299⟩, True.intro⟩, step9300⟩, step9301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3882 : Forces 14 118 8 [1,0,0,0,0,3,0,0,5,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49754939889e6962882),(2,p 0x36d94a4954c839879a4922082),(2,p 0xd94a51344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
