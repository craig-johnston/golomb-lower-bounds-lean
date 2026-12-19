import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11520 : Forces 14 118 9 [1,0,0,0,7,6,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc20e51e6962882),(2,p 0x1b6d529282641cc1ce51a4922082),(2,p 0xdaa99294111ce61238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40147 : Forces 14 118 11 [1,8,0,0,7,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76886 : Forces 14 118 12 [1,8,10,0,7,6,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76887 : Forces 14 118 12 [1,8,10,11,7,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step76888 : Forces 14 118 12 [1,8,10,0,7,6,11,4,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb6a94940949c68a41842082102),(1,p 0x6554c94a02108),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step76889 : Forces 14 118 12 [1,8,10,0,7,6,0,4,11,0,0,3,2] [] Required := by
  refine priced 10001 [(103,p 0x36d9aa48d520a94730a39488e41862083102),(461,p 0x36d9aa48d520a92730939488c41862083102),(154,p 0x36d9aa48d520a92730939468c41852082902),(461,p 0x3652944473982108)] ?_
  decide +kernel

theorem step124771 : Forces 14 118 13 [1,8,10,0,7,6,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124772 : Forces 14 118 13 [1,8,10,12,7,6,0,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step124773 : Forces 14 118 13 [1,8,10,0,7,6,12,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step124774 : Forces 14 118 13 [1,8,10,0,7,6,0,4,12,11,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124775 : Forces 14 118 13 [1,8,10,0,7,6,0,4,0,11,12,3,2] [] Required := by
  refine priced 10006 [(455,p 0x6cd4a0a92730939488c41862083102),(909,p 0x1529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step76890 : Forces 14 118 12 [1,8,10,0,7,6,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124772⟩, True.intro⟩, True.intro⟩, step124773⟩, True.intro⟩, step124774⟩, True.intro⟩, step124775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124776 : Forces 14 118 13 [1,8,10,0,7,6,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839478c41852082902),(2,p 0x1b54a4a0990730739468841842082102),(2,p 0xaa64a504473982108)] ?_
  decide +kernel

theorem step124777 : Forces 14 118 13 [1,8,10,12,7,6,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step124778 : Forces 14 118 13 [1,8,10,0,7,6,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124779 : Forces 14 118 13 [1,8,10,0,7,6,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step179920 : Forces 14 118 16 [1,8,10,0,7,6,0,4,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step179921 : Forces 14 118 16 [1,8,10,15,7,6,0,4,0,12,11,3,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step179922 : Forces 14 118 16 [1,8,10,0,7,6,15,4,0,12,11,3,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step179923 : Forces 14 118 16 [1,8,10,0,7,6,0,4,15,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step171802 : Forces 14 118 15 [1,8,10,0,7,6,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step179920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179921⟩, True.intro⟩, True.intro⟩, step179922⟩, True.intro⟩, step179923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156644 : Forces 14 118 14 [1,8,10,0,7,6,0,4,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171802
  decide +kernel

theorem step124780 : Forces 14 118 13 [1,8,10,0,7,6,0,4,0,12,11,3,2] [] Required := by
  refine advance 4 6 ?_ step156644
  decide +kernel

theorem step76891 : Forces 14 118 12 [1,8,10,0,7,6,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step124776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124777⟩, True.intro⟩, True.intro⟩, step124778⟩, True.intro⟩, step124779⟩, step124780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40148 : Forces 14 118 11 [1,8,10,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76887⟩, True.intro⟩, True.intro⟩, step76888⟩, True.intro⟩, step76889⟩, step76890⟩, step76891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40149 : Forces 14 118 11 [1,8,0,10,7,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cd4a0992730839441c834618830c2),(2,p 0x6db54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step40150 : Forces 14 118 11 [1,8,0,0,7,6,10,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step40151 : Forces 14 118 11 [1,8,0,0,7,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step40152 : Forces 14 118 11 [1,8,0,0,7,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x6cd5a8d9a941528e612729134618830c2),(278,p 0x6cd5a8d9a941524e610729134618830c2),(555,p 0x6cd5a8a94941120e610728d24318818c2)] ?_
  decide +kernel

theorem step40153 : Forces 14 118 11 [1,8,0,0,7,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step21521 : Forces 14 118 10 [1,8,0,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40148⟩, step40149⟩, True.intro⟩, True.intro⟩, step40150⟩, True.intro⟩, step40151⟩, step40152⟩, step40153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11521 : Forces 14 118 9 [1,8,0,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21521
  decide +kernel

theorem step21522 : Forces 14 118 10 [1,0,8,0,7,6,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76892 : Forces 14 118 12 [1,9,8,0,7,6,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76893 : Forces 14 118 12 [1,9,8,11,7,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step76894 : Forces 14 118 12 [1,9,8,0,7,6,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step76895 : Forces 14 118 12 [1,9,8,0,7,6,0,4,11,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0xd94a5111ce6122106)] ?_
  decide +kernel

theorem step124781 : Forces 14 118 13 [1,9,8,0,7,6,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124782 : Forces 14 118 13 [1,9,8,12,7,6,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124783 : Forces 14 118 13 [1,9,8,0,7,6,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step124784 : Forces 14 118 13 [1,9,8,0,7,6,0,4,12,11,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124785 : Forces 14 118 13 [1,9,8,0,7,6,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76896 : Forces 14 118 12 [1,9,8,0,7,6,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124782⟩, True.intro⟩, True.intro⟩, step124783⟩, True.intro⟩, step124784⟩, True.intro⟩, step124785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76897 : Forces 14 118 12 [1,9,8,0,7,6,0,4,0,0,11,3,2] [] Required := by
  refine priced 10001 [(870,p 0x1b54a4a0890730839468a41842082102),(434,p 0x36a92941120e6162106),(435,p 0x2a992940839c2108),(2174,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step40154 : Forces 14 118 11 [1,9,8,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76893⟩, True.intro⟩, True.intro⟩, step76894⟩, True.intro⟩, step76895⟩, step76896⟩, step76897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21523 : Forces 14 118 10 [1,9,8,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40154
  decide +kernel

theorem step21524 : Forces 14 118 10 [1,0,8,9,7,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21525 : Forces 14 118 10 [1,0,8,0,7,6,9,4,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step21526 : Forces 14 118 10 [1,0,8,0,7,6,0,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step21527 : Forces 14 118 10 [1,0,8,0,7,6,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21528 : Forces 14 118 10 [1,0,8,0,7,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9a941524e61272911c831a3082),(271,p 0x36d98941324e610728d1883162882),(135,p 0x36a94941320e610728d1483122082),(405,p 0x36a92941120e60e728b14830e1882),(676,p 0x154c94a041ce10840e1882)] ?_
  decide +kernel

theorem step11522 : Forces 14 118 9 [1,0,8,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21523⟩, True.intro⟩, step21524⟩, True.intro⟩, True.intro⟩, step21525⟩, True.intro⟩, step21526⟩, step21527⟩, step21528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11523 : Forces 14 118 9 [1,0,0,8,7,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step11524 : Forces 14 118 9 [1,0,0,0,7,6,8,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb6d9a940a49c524c29252269a3082),(30,p 0xdb6d9a940a49c524c25252269a3082),(91,p 0xdb6d9a940949c4a4c25252269a3082),(30,p 0x6db6cd4a04a4e25261a69a3082),(182,p 0x6db5cb4a04a4e25261a6922082),(606,p 0x36daa525025271a4922082),(303,p 0x1b55325281238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11525 : Forces 14 118 9 [1,0,0,0,7,6,0,4,8,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step11526 : Forces 14 118 9 [1,0,0,0,7,6,0,4,0,8,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11527 : Forces 14 118 9 [1,0,0,0,7,6,0,4,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step4860 : Forces 14 118 8 [1,0,0,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11521⟩, step11522⟩, step11523⟩, True.intro⟩, True.intro⟩, step11524⟩, True.intro⟩, step11525⟩, step11526⟩, step11527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4861 : Forces 14 118 8 [1,0,0,0,0,6,7,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(230,p 0x1b6db35281a938d498aa68a24082),(804,p 0xdb6a94940949c79a4922082),(345,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step11528 : Forces 14 118 9 [1,0,0,0,0,6,0,4,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9054939889e6962882),(2,p 0x1b6ca52452904c839879a4922082),(2,p 0x36529444739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40155 : Forces 14 118 11 [1,8,0,0,0,6,0,4,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step124786 : Forces 14 118 13 [1,8,10,0,0,6,0,4,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step156645 : Forces 14 118 14 [1,8,10,12,0,6,0,4,7,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step156646 : Forces 14 118 14 [1,8,10,12,13,6,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156647 : Forces 14 118 14 [1,8,10,12,0,6,13,4,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step156648 : Forces 14 118 14 [1,8,10,12,0,6,0,4,7,13,0,3,2] [] Required := by
  refine priced 5001 [(184,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(147,p 0x1b356a1ab48d5a0a92731118a40c51852882942),(257,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step156649 : Forces 14 118 14 [1,8,10,12,0,6,0,4,7,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124787 : Forces 14 118 13 [1,8,10,12,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step156645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156646⟩, True.intro⟩, step156647⟩, True.intro⟩, True.intro⟩, step156648⟩, step156649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124788 : Forces 14 118 13 [1,8,10,0,12,6,0,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124789 : Forces 14 118 13 [1,8,10,0,0,6,12,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step124790 : Forces 14 118 13 [1,8,10,0,0,6,0,4,7,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step156650 : Forces 14 118 14 [1,8,10,0,0,6,0,4,7,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e62278c41852082902),(2,p 0x1b294914a41320e61e68841842082102),(2,p 0x14a5111ce61a2108)] ?_
  decide +kernel

theorem step171803 : Forces 14 118 15 [1,8,10,13,0,6,0,4,7,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step171804 : Forces 14 118 15 [1,8,10,13,14,6,0,4,7,0,12,3,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520a94730939439c8),(666,p 0x294a2239cc)] ?_
  decide +kernel

theorem step171805 : Forces 14 118 15 [1,8,10,13,0,6,14,4,7,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171806 : Forces 14 118 15 [1,8,10,13,0,6,0,4,7,14,12,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step156651 : Forces 14 118 14 [1,8,10,13,0,6,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step171803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171804⟩, True.intro⟩, step171805⟩, True.intro⟩, True.intro⟩, step171806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156652 : Forces 14 118 14 [1,8,10,0,13,6,0,4,7,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156653 : Forces 14 118 14 [1,8,10,0,0,6,13,4,7,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step156654 : Forces 14 118 14 [1,8,10,0,0,6,0,4,7,13,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step124791 : Forces 14 118 13 [1,8,10,0,0,6,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step156650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156651⟩, step156652⟩, True.intro⟩, step156653⟩, True.intro⟩, True.intro⟩, step156654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76898 : Forces 14 118 12 [1,8,10,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step124786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124787⟩, step124788⟩, True.intro⟩, step124789⟩, True.intro⟩, True.intro⟩, step124790⟩, step124791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40156 : Forces 14 118 11 [1,8,10,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step76898
  decide +kernel

theorem step40157 : Forces 14 118 11 [1,8,0,10,0,6,0,4,7,0,0,3,2] [] Required := by
  refine priced 9999 [(530,p 0x6db35491aa41528e626414834618830c2),(379,p 0x6db294914a41324e61a314824418820c2),(152,p 0x36a94a49320e61a294824318818c2),(75,p 0x356b0e738529418c6),(682,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step40158 : Forces 14 118 11 [1,8,0,0,10,6,0,4,7,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step40159 : Forces 14 118 11 [1,8,0,0,0,6,10,4,7,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa40a51c528c4d134518828c2),(416,p 0x1b6ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40160 : Forces 14 118 11 [1,8,0,0,0,6,0,4,7,10,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40161 : Forces 14 118 11 [1,8,0,0,0,6,0,4,7,0,10,3,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9235482a49cc44d2c418820c2),(2353,p 0x14a50839c59218c6),(3530,p 0x59218c6)] ?_
  decide +kernel

theorem step21529 : Forces 14 118 10 [1,8,0,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step40155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40156⟩, step40157⟩, step40158⟩, True.intro⟩, step40159⟩, True.intro⟩, True.intro⟩, step40160⟩, step40161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11529 : Forces 14 118 9 [1,8,0,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21529
  decide +kernel

theorem step11530 : Forces 14 118 9 [1,0,8,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine priced 9998 [(533,p 0xdb66a9235482a51cc4cf18831a3082),(134,p 0xdb65a9229482649cc34d1483122082),(66,p 0xdae529229482649cc34d1083122082),(534,p 0x6d529492239cc34910830e1882),(266,p 0x1b294a2239cc34910830e1882),(134,p 0x10840a1082)] ?_
  decide +kernel

theorem step11531 : Forces 14 118 9 [1,0,0,8,0,6,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xdb66a9235482a51cc4c829069a3082),(527,p 0xdb2529229482649cc3462904922082),(526,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step11532 : Forces 14 118 9 [1,0,0,0,8,6,0,4,7,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step11533 : Forces 14 118 9 [1,0,0,0,0,6,8,4,7,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb66a92354814a38a518aa269a3082),(30,p 0xdb66a92354814a38a5189a269a3082),(91,p 0x36d9aa48d5209a269a3082),(30,p 0x36d9aa48d52089a69a3082),(182,p 0x36d96a48b52079a6922082),(606,p 0x36d94a48a52079a4922082),(303,p 0x6ca52869238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11534 : Forces 14 118 9 [1,0,0,0,0,6,0,4,7,8,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11535 : Forces 14 118 9 [1,0,0,0,0,6,0,4,7,0,8,3,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step4862 : Forces 14 118 8 [1,0,0,0,0,6,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11529⟩, step11530⟩, step11531⟩, step11532⟩, True.intro⟩, step11533⟩, True.intro⟩, True.intro⟩, step11534⟩, step11535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11536 : Forces 14 118 9 [1,0,0,0,0,6,0,4,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939889e6962882),(2,p 0x1b356a2a52504c839879a4922082),(2,p 0x356b264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40162 : Forces 14 118 11 [1,8,0,0,0,6,0,4,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step76899 : Forces 14 118 12 [1,8,10,0,0,6,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76900 : Forces 14 118 12 [1,8,10,11,0,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94731120a40c51862883142),(833,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step124792 : Forces 14 118 13 [1,8,10,0,11,6,0,4,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124793 : Forces 14 118 13 [1,8,10,12,11,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124794 : Forces 14 118 13 [1,8,10,0,11,6,12,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step124795 : Forces 14 118 13 [1,8,10,0,11,6,0,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step124796 : Forces 14 118 13 [1,8,10,0,11,6,0,4,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76901 : Forces 14 118 12 [1,8,10,0,11,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step124792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124793⟩, True.intro⟩, True.intro⟩, step124794⟩, True.intro⟩, step124795⟩, True.intro⟩, step124796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76902 : Forces 14 118 12 [1,8,10,0,0,6,11,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025272258841842082102)] ?_
  decide +kernel

theorem step76903 : Forces 14 118 12 [1,8,10,0,0,6,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step76904 : Forces 14 118 12 [1,8,10,0,0,6,0,4,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step40163 : Forces 14 118 11 [1,8,10,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76900⟩, step76901⟩, True.intro⟩, step76902⟩, True.intro⟩, step76903⟩, True.intro⟩, step76904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40164 : Forces 14 118 11 [1,8,0,10,0,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step40165 : Forces 14 118 11 [1,8,0,0,10,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d9a941528e612729134618830c2),(151,p 0x6cd5a8a94941320e610728d2c418820c2),(51,p 0x6cd5a8a94941120e60e728d2c418820c2),(555,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step40166 : Forces 14 118 11 [1,8,0,0,0,6,10,4,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step40167 : Forces 14 118 11 [1,8,0,0,0,6,0,4,10,7,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40168 : Forces 14 118 11 [1,8,0,0,0,6,0,4,0,7,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21530 : Forces 14 118 10 [1,8,0,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step40162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40163⟩, step40164⟩, step40165⟩, True.intro⟩, step40166⟩, True.intro⟩, step40167⟩, True.intro⟩, step40168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11537 : Forces 14 118 9 [1,8,0,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21530
  decide +kernel

theorem step21531 : Forces 14 118 10 [1,0,8,0,0,6,0,4,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76905 : Forces 14 118 12 [1,9,8,0,0,6,0,4,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76906 : Forces 14 118 12 [1,9,8,11,0,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step76907 : Forces 14 118 12 [1,9,8,0,11,6,0,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step76908 : Forces 14 118 12 [1,9,8,0,0,6,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step76909 : Forces 14 118 12 [1,9,8,0,0,6,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step76910 : Forces 14 118 12 [1,9,8,0,0,6,0,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step40169 : Forces 14 118 11 [1,9,8,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step76905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76906⟩, step76907⟩, True.intro⟩, step76908⟩, True.intro⟩, step76909⟩, True.intro⟩, step76910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21532 : Forces 14 118 10 [1,9,8,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40169
  decide +kernel

theorem step21533 : Forces 14 118 10 [1,0,8,9,0,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21534 : Forces 14 118 10 [1,0,8,0,9,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21535 : Forces 14 118 10 [1,0,8,0,0,6,9,4,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21536 : Forces 14 118 10 [1,0,8,0,0,6,0,4,9,7,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21537 : Forces 14 118 10 [1,0,8,0,0,6,0,4,0,7,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11538 : Forces 14 118 9 [1,0,8,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step21531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21532⟩, True.intro⟩, step21533⟩, step21534⟩, True.intro⟩, step21535⟩, True.intro⟩, step21536⟩, True.intro⟩, step21537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11539 : Forces 14 118 9 [1,0,0,8,0,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step11540 : Forces 14 118 9 [1,0,0,0,8,6,0,4,0,7,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11541 : Forces 14 118 9 [1,0,0,0,0,6,8,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11542 : Forces 14 118 9 [1,0,0,0,0,6,0,4,8,7,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11543 : Forces 14 118 9 [1,0,0,0,0,6,0,4,0,7,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5044839869a48e1882)] ?_
  decide +kernel

theorem step4863 : Forces 14 118 8 [1,0,0,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step11536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11537⟩, step11538⟩, step11539⟩, step11540⟩, True.intro⟩, step11541⟩, True.intro⟩, step11542⟩, True.intro⟩, step11543⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
