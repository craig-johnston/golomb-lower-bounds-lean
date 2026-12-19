import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6317 : Forces 14 118 9 [1,0,7,0,0,4,0,6,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25332 : Forces 14 118 11 [1,8,7,0,0,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25333 : Forces 14 118 11 [1,8,7,10,0,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step46989 : Forces 14 118 12 [1,8,7,0,10,4,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46990 : Forces 14 118 12 [1,8,7,11,10,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46991 : Forces 14 118 12 [1,8,7,0,10,4,11,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step46992 : Forces 14 118 12 [1,8,7,0,10,4,0,6,11,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a94730939478c41862083102),(715,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step85500 : Forces 14 118 13 [1,8,7,0,10,4,0,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85501 : Forces 14 118 13 [1,8,7,12,10,4,0,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85502 : Forces 14 118 13 [1,8,7,0,10,4,12,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85503 : Forces 14 118 13 [1,8,7,0,10,4,0,6,12,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85504 : Forces 14 118 13 [1,8,7,0,10,4,0,6,0,11,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46993 : Forces 14 118 12 [1,8,7,0,10,4,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85501⟩, True.intro⟩, True.intro⟩, step85502⟩, True.intro⟩, step85503⟩, True.intro⟩, step85504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46994 : Forces 14 118 12 [1,8,7,0,10,4,0,6,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25334 : Forces 14 118 11 [1,8,7,0,10,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46990⟩, True.intro⟩, True.intro⟩, step46991⟩, True.intro⟩, step46992⟩, step46993⟩, step46994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25335 : Forces 14 118 11 [1,8,7,0,0,4,10,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step25336 : Forces 14 118 11 [1,8,7,0,0,4,0,6,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step46995 : Forces 14 118 12 [1,8,7,0,0,4,0,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46996 : Forces 14 118 12 [1,8,7,11,0,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step46997 : Forces 14 118 12 [1,8,7,0,11,4,0,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46998 : Forces 14 118 12 [1,8,7,0,0,4,11,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step46999 : Forces 14 118 12 [1,8,7,0,0,4,0,6,11,10,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e62678c41862083102),(555,p 0xd9ab51320e61e58841842082102)] ?_
  decide +kernel

theorem step47000 : Forces 14 118 12 [1,8,7,0,0,4,0,6,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25337 : Forces 14 118 11 [1,8,7,0,0,4,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46996⟩, step46997⟩, True.intro⟩, step46998⟩, True.intro⟩, step46999⟩, True.intro⟩, step47000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25338 : Forces 14 118 11 [1,8,7,0,0,4,0,6,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13346 : Forces 14 118 10 [1,8,7,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25333⟩, step25334⟩, True.intro⟩, step25335⟩, True.intro⟩, step25336⟩, step25337⟩, step25338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6318 : Forces 14 118 9 [1,8,7,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13346
  decide +kernel

theorem step6319 : Forces 14 118 9 [1,0,7,8,0,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0xdb6a94941320e61e314818a3122082),(834,p 0x6db54a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step6320 : Forces 14 118 9 [1,0,7,0,8,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(395,p 0xdb6d9a941528e612728f1c831a3082),(526,p 0xdb6b94941320e610728d1883122082),(263,p 0x1b55325282239cc10840e1882),(395,p 0xcaa4a521ce70e1882),(132,p 0x294a0a1082)] ?_
  decide +kernel

theorem step6321 : Forces 14 118 9 [1,0,7,0,0,4,8,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0xdb6c94940a49c524c44d1883122082),(790,p 0xdb6a94940949c4a4c44d1483122082),(263,p 0x6db54a4a04a4e3cd1083122082),(263,p 0x36aaa4a5034910830e1882),(263,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step6322 : Forces 14 118 9 [1,0,7,0,0,4,0,6,8,0,0,2,3] [] Required := by
  refine priced 10002 [(531,p 0xdb66a9235482a51cc4cf18831a3082),(133,p 0xdb6629229482649cc34d1883122082),(29,p 0x6d529492641cc34d1083122082),(620,p 0x6d529492241cc34910830e1882),(206,p 0x6ca52839ce34910830e1882),(207,p 0x10840a1082)] ?_
  decide +kernel

theorem step6323 : Forces 14 118 9 [1,0,7,0,0,4,0,6,0,8,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xd9ab51b35282a51cc4d11c831a3082),(238,p 0xd9ab51b35282a51cc4cf18831a3082),(555,p 0xd9ab51529282641cc3cd1083122082),(80,p 0xd9ab51529282241cc3cd1083122082),(238,p 0xd9ab51529282241cc3cb10830e1882)] ?_
  decide +kernel

theorem step6324 : Forces 14 118 9 [1,0,7,0,0,4,0,6,0,0,8,2,3] [] Required := by
  refine priced 10000 [(313,p 0x6db2d282649cc44d1883162882),(244,p 0x6d929282649cc44d1883122082),(190,p 0x6d929282649cc3cd1883122082),(245,p 0x6d729282641cc3cd1883122082),(81,p 0x6d525282641cc34d1483122082),(136,p 0x6d525282241cc34910830e1882),(598,p 0x154c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step2722 : Forces 14 118 8 [1,0,7,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6318⟩, True.intro⟩, step6319⟩, step6320⟩, True.intro⟩, step6321⟩, True.intro⟩, step6322⟩, step6323⟩, step6324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2723 : Forces 14 118 8 [1,0,0,7,0,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x1b6db35282a49cc4c829069a3082),(416,p 0x1b6d529282649cc3c62904922082),(417,p 0x1b6d525282641cc3462904922082)] ?_
  decide +kernel

theorem step2724 : Forces 14 118 8 [1,0,0,0,7,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 10004 [(370,p 0x1b6db35282a51cc24e52279a3082),(186,p 0x1b6db35282a49cc24e51e69a3082),(370,p 0x1b6d529282241cc20e51a58e1882),(185,p 0xdaa99294111ce61238e1882),(556,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step2725 : Forces 14 118 8 [1,0,0,0,0,4,7,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(85,p 0x1b6db35281a938d498daa9a64882),(86,p 0x1b6db35281a938d498aaa8a24082),(940,p 0xdb6a94940949c79a4922082),(342,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step2726 : Forces 14 118 8 [1,0,0,0,0,4,0,6,7,0,0,2,3] [] Required := by
  refine priced 10001 [(499,p 0x1b6cd5246a9054a3989a269a3082),(78,p 0x1b6cd5245a904c939879a5922082),(210,p 0x1b6ca52452904c939879a4922082),(473,p 0xdaa529244739869248e1882),(26,p 0x36529444739869238e1882),(236,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step2727 : Forces 14 118 8 [1,0,0,0,0,4,0,6,0,7,0,2,3] [] Required := by
  refine priced 9998 [(347,p 0x1b356a366a5054a39899e69a3082),(70,p 0x1b356a2a52504c839889a4922082),(764,p 0x1b356a2a52504c839879a4922082),(69,p 0x1b356a2a52504c839879a48e1882),(69,p 0x1b356a2a525044839879648e1882),(278,p 0x529438a1082)] ?_
  decide +kernel

theorem step2728 : Forces 14 118 8 [1,0,0,0,0,4,0,6,0,0,7,2,3] [] Required := by
  refine priced 10001 [(366,p 0xdb65a504c939889e6922082),(305,p 0xdb652504c939889a6922082),(183,p 0xdae4a5044839879a4922082),(183,p 0xdaa4a5044839879a48e1882),(243,p 0xdaa4a5044839869648e1882),(122,p 0xca64a5044839869648e1882),(976,p 0x12948739c59238a1082),(366,p 0x94a459238a1082)] ?_
  decide +kernel

theorem step2729 : Forces 14 118 8 [1,0,0,0,0,4,0,0,6,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49754939889e6962882),(2,p 0x36d94a4954c839879a4922082),(2,p 0xd94a51344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
