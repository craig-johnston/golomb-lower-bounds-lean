import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9921 : Forces 14 118 9 [1,0,7,0,0,5,0,3,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35997 : Forces 14 118 11 [1,8,7,0,0,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35998 : Forces 14 118 11 [1,8,7,10,0,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6d529282641cc3462902946),(834,p 0x1b5d529282641cc3462902946),(416,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step35999 : Forces 14 118 11 [1,8,7,0,10,5,0,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step36000 : Forces 14 118 11 [1,8,7,0,0,5,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step36001 : Forces 14 118 11 [1,8,7,0,0,5,0,3,10,0,0,4,2] [] Required := by
  refine priced 10001 [(525,p 0x6db35491aa41528e62678c41862083102),(48,p 0x6db35491aa41524e62268c41852082902),(262,p 0x6d7294914a41320e61a58841842082102),(287,p 0xdaa52924483986922106),(405,p 0xd94a50839c6922106)] ?_
  decide +kernel

theorem step68287 : Forces 14 118 12 [1,8,7,0,0,5,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68288 : Forces 14 118 12 [1,8,7,11,0,5,0,3,0,10,0,4,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step68289 : Forces 14 118 12 [1,8,7,0,11,5,0,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step68290 : Forces 14 118 12 [1,8,7,0,0,5,11,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step68291 : Forces 14 118 12 [1,8,7,0,0,5,0,3,11,10,0,4,2] [] Required := by
  refine priced 102 [(4,p 0x366ad435691ab41528e62688c41862083102),(3,p 0x366ad435691ab41528e62268c41852082902),(2,p 0xd9ab51324e61a68841842082102),(2,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step68292 : Forces 14 118 12 [1,8,7,0,0,5,0,3,0,10,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step36002 : Forces 14 118 11 [1,8,7,0,0,5,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68288⟩, step68289⟩, True.intro⟩, step68290⟩, True.intro⟩, step68291⟩, True.intro⟩, step68292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36003 : Forces 14 118 11 [1,8,7,0,0,5,0,3,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step19040 : Forces 14 118 10 [1,8,7,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35998⟩, step35999⟩, True.intro⟩, step36000⟩, True.intro⟩, step36001⟩, step36002⟩, step36003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9922 : Forces 14 118 9 [1,8,7,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19040
  decide +kernel

theorem step9923 : Forces 14 118 9 [1,0,7,8,0,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 9997 [(135,p 0xdb6d9a941528e62641481ca31a3082),(135,p 0xdb6d9a941324e622314818a31a3082),(135,p 0xdb6a94941324e61e314818a3122082),(271,p 0xdb6a94941324e61e314814a3122082),(135,p 0xdb6a94941320e61e314814a3122082),(135,p 0x6db54a4a0990730f18a4122082),(135,p 0x6db54a4a0990730d18a4122082),(270,p 0x6d754a4a0990730d18a4122082),(135,p 0x6d754a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step9924 : Forces 14 118 9 [1,0,7,0,8,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 10003 [(247,p 0xdb6d9a941528e612729118831a3082),(247,p 0xdb6d9a941524e612729118831a3082),(123,p 0xdb6a94941320e610728d1483122082),(371,p 0xdb6a94941120e610728d14830e1882),(370,p 0x6d54c94a041ce10840e1882)] ?_
  decide +kernel

theorem step9925 : Forces 14 118 9 [1,0,7,0,0,5,8,3,0,0,0,4,2] [] Required := by
  refine priced 10003 [(197,p 0xdb6d9a940d49c5a4c5532483224082),(57,p 0xdb6b94940a49c4a4c3cd1083122082),(782,p 0x6db54a4a04a4e3cd1083122082),(58,p 0x6db54a4a04a4e34910830e1882),(24,p 0x6d54c94a04a4e34910830e1882),(446,p 0xdaa992940d10840e1882),(24,p 0x2a992940b10840e1882)] ?_
  decide +kernel

theorem step9926 : Forces 14 118 9 [1,0,7,0,0,5,0,3,8,0,0,4,2] [] Required := by
  refine priced 9996 [(30,p 0xdb66a9235482a51cc4d120831a3082),(515,p 0xdb66a9235482a51cc4cf18831a3082),(273,p 0xdae529229482641cc34b1083122082),(182,p 0xdae529229482641cc34910830e1882),(545,p 0x6ca52841ce34910830e1882)] ?_
  decide +kernel

theorem step9927 : Forces 14 118 9 [1,0,7,0,0,5,0,3,0,8,0,4,2] [] Required := by
  refine priced 10002 [(404,p 0xd9ab51b35282a51cc4d118831a3082),(202,p 0xd9ab51529282641cc44d1483122082),(303,p 0xd9ab51529282641cc3cd1083122082),(101,p 0xd9ab51529282241cc3cd1083122082),(253,p 0xd9ab51529282241cc34910830e1882)] ?_
  decide +kernel

theorem step9928 : Forces 14 118 9 [1,0,7,0,0,5,0,3,0,0,8,4,2] [] Required := by
  refine priced 10002 [(38,p 0x6db35282e51cc4d11c831a3082),(363,p 0x6db35282649cc44d18831a3082),(38,p 0x6d92d282649cc44d18831a3082),(305,p 0x6d92d282649cc44d1883122082),(38,p 0x6d529282641cc44d1883122082),(20,p 0x5d325282241cc34d1883122082),(858,p 0x5d325282241cc34910830e1882)] ?_
  decide +kernel

theorem step4213 : Forces 14 118 8 [1,0,7,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9922⟩, True.intro⟩, step9923⟩, step9924⟩, True.intro⟩, step9925⟩, True.intro⟩, step9926⟩, step9927⟩, step9928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4214 : Forces 14 118 8 [1,0,0,7,0,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(175,p 0x1b6db35282a51cc4c829069a3082),(176,p 0x1b6db35282a49cc4c829069a3082),(526,p 0x1b6d529282649cc3c62905922082),(176,p 0x1b6d529282641cc3c62904922082),(175,p 0x1b6d529282641cc3462904922082),(526,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4215 : Forces 14 118 8 [1,0,0,0,7,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(543,p 0x1b6db35282a49cc24e52269a3082),(226,p 0x1b6d529282641cc20e51a5922082),(181,p 0x1b6d529282241cc20e51648e1882),(272,p 0xdaa99294111ce61238e1882),(226,p 0x5ca52838a1082),(136,p 0x38a1082)] ?_
  decide +kernel

theorem step4216 : Forces 14 118 8 [1,0,0,0,0,5,7,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(85,p 0x1b6db35281a938d498daa9a64882),(86,p 0x1b6db35281a938d498aaa8a24082),(940,p 0xdb6a94940949c79a4922082),(342,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step4217 : Forces 14 118 8 [1,0,0,0,0,5,0,3,7,0,0,4,2] [] Required := by
  refine priced 9999 [(276,p 0x1b6cd5246a9054a3989a269a3082),(277,p 0x1b6cd5246a9054a39899e69a3082),(230,p 0x1b6cb52452904c939879a4922082),(231,p 0xdaa529244839869248e1882),(184,p 0x36529444739869238e1882),(507,p 0x2d6b1238a1082)] ?_
  decide +kernel

theorem step4218 : Forces 14 118 8 [1,0,0,0,0,5,0,3,0,7,0,4,2] [] Required := by
  refine priced 10004 [(388,p 0x1b356a366a5054a3989a269a3082),(38,p 0x1b356a2a52504c839889a4922082),(543,p 0x1b356a2a52504c839879a4922082),(39,p 0x1b356a2a52504c839879a48e1882),(116,p 0x1b356a2a525044839879a48e1882),(155,p 0x1b356a2a525044839869648e1882),(620,p 0x38a1082)] ?_
  decide +kernel

theorem step9929 : Forces 14 118 9 [1,0,0,0,0,5,0,3,0,0,7,4,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5054939889e6962882),(2,p 0xdaa52504c839879a4922082),(2,p 0xaa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step36004 : Forces 14 118 11 [1,8,0,0,0,5,0,3,0,0,7,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step36005 : Forces 14 118 11 [1,8,10,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine priced 10001 [(417,p 0x36b94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(1667,p 0xba64a504473986922106),(1667,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step114685 : Forces 14 118 13 [1,8,0,10,0,5,0,3,0,0,7,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step114686 : Forces 14 118 13 [1,8,12,10,0,5,0,3,0,0,7,4,2] [] Required := by
  refine priced 11 [(2,p 0x36a92941120e61a3148),(1,p 0xaa64a50447398314a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step114687 : Forces 14 118 13 [1,8,0,10,12,5,0,3,0,0,7,4,2] [] Required := by
  refine priced 10000 [(625,p 0x1b6cd4a0a92730939441c834618830c2),(312,p 0x6d325282241cc24318818c2),(313,p 0x5d325282241cc24318818c2)] ?_
  decide +kernel

theorem step114688 : Forces 14 118 13 [1,8,0,10,0,5,12,3,0,0,7,4,2] [] Required := by
  refine priced 5 [(1,p 0x65325281a294824318818c2),(1,p 0x2a992940529418c6),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step168673 : Forces 14 118 15 [1,8,0,10,0,5,0,3,12,0,7,4,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step183460 : Forces 14 118 17 [1,8,14,10,0,5,0,3,12,0,7,4,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step185756 : Forces 14 118 18 [1,8,14,10,16,5,0,3,12,0,7,4,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185757 : Forces 14 118 18 [1,8,14,10,16,5,17,3,12,0,7,4,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step185758 : Forces 14 118 18 [1,8,14,10,16,5,0,3,12,17,7,4,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step183461 : Forces 14 118 17 [1,8,14,10,16,5,0,3,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step185756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185757⟩, True.intro⟩, True.intro⟩, step185758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183462 : Forces 14 118 17 [1,8,14,10,0,5,16,3,12,0,7,4,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step183463 : Forces 14 118 17 [1,8,14,10,0,5,0,3,12,16,7,4,2] [] Required := by
  refine collision 0 3 9 11 23 ?_
  decide +kernel

theorem step177880 : Forces 14 118 16 [1,8,14,10,0,5,0,3,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step183460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183461⟩, True.intro⟩, step183462⟩, True.intro⟩, True.intro⟩, step183463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168674 : Forces 14 118 15 [1,8,14,10,0,5,0,3,12,0,7,4,2] [] Required := by
  refine advance 7 9 ?_ step177880
  decide +kernel

theorem step168675 : Forces 14 118 15 [1,8,0,10,14,5,0,3,12,0,7,4,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step168676 : Forces 14 118 15 [1,8,0,10,0,5,14,3,12,0,7,4,2] [] Required := by
  refine priced 8 [(1,p 0x365a922d481e314824418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step168677 : Forces 14 118 15 [1,8,0,10,0,5,0,3,12,14,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step151096 : Forces 14 118 14 [1,8,0,10,0,5,0,3,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step168673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168674⟩, True.intro⟩, step168675⟩, True.intro⟩, step168676⟩, True.intro⟩, True.intro⟩, step168677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114689 : Forces 14 118 13 [1,8,0,10,0,5,0,3,12,0,7,4,2] [] Required := by
  refine advance 10 13 ?_ step151096
  decide +kernel

theorem step114690 : Forces 14 118 13 [1,8,0,10,0,5,0,3,0,12,7,4,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step68293 : Forces 14 118 12 [1,8,0,10,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step114685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114686⟩, True.intro⟩, step114687⟩, True.intro⟩, step114688⟩, True.intro⟩, step114689⟩, step114690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36006 : Forces 14 118 11 [1,8,0,10,0,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 10 12 ?_ step68293
  decide +kernel

theorem step36007 : Forces 14 118 11 [1,8,0,0,10,5,0,3,0,0,7,4,2] [] Required := by
  refine priced 9997 [(256,p 0x36d9a941528e612729134618830c2),(513,p 0x36a92941120e60e728d24318818c2),(513,p 0x194c94a0890730d24318818c2),(513,p 0x174c94a0890730b1c318818c2),(1282,p 0x55325281218c6)] ?_
  decide +kernel

theorem step36008 : Forces 14 118 11 [1,8,0,0,0,5,10,3,0,0,7,4,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step36009 : Forces 14 118 11 [1,8,0,0,0,5,0,3,10,0,7,4,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step36010 : Forces 14 118 11 [1,8,0,0,0,5,0,3,0,10,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step19041 : Forces 14 118 10 [1,8,0,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step36004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36005⟩, step36006⟩, step36007⟩, True.intro⟩, step36008⟩, True.intro⟩, step36009⟩, step36010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9930 : Forces 14 118 9 [1,8,0,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step19041
  decide +kernel

theorem step9931 : Forces 14 118 9 [1,0,8,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine priced 10002 [(38,p 0x6db35282e51cc4d11c831a3082),(363,p 0x6db35282649cc44d18831a3082),(38,p 0x6d92d282649cc44d18831a3082),(305,p 0x6d92d282649cc44d1883122082),(38,p 0x6d529282641cc44d1883122082),(20,p 0x5d325282241cc34d1883122082),(858,p 0x5d325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9932 : Forces 14 118 9 [1,0,0,8,0,5,0,3,0,0,7,4,2] [] Required := by
  refine priced 10001 [(180,p 0x6db35282a49cc4c829069a3082),(359,p 0x6db35282a49cc4482906962882),(299,p 0x6d529282641cc3462904922082),(599,p 0x5d325282241cc34529048e1882),(60,p 0x4c94a038a1082)] ?_
  decide +kernel

theorem step9933 : Forces 14 118 9 [1,0,0,0,8,5,0,3,0,0,7,4,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step9934 : Forces 14 118 9 [1,0,0,0,0,5,8,3,0,0,7,4,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step9935 : Forces 14 118 9 [1,0,0,0,0,5,0,3,8,0,7,4,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step9936 : Forces 14 118 9 [1,0,0,0,0,5,0,3,0,8,7,4,2] [] Required := by
  refine priced 10002 [(217,p 0x366a504c939889a6922082),(1305,p 0x2a52504c839879a4922082),(435,p 0x992940739c69238a1082)] ?_
  decide +kernel

theorem step4219 : Forces 14 118 8 [1,0,0,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step9929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9930⟩, step9931⟩, step9932⟩, step9933⟩, True.intro⟩, step9934⟩, True.intro⟩, step9935⟩, step9936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1026 : Forces 14 118 6 [1,0,0,0,0,0,5,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(247,p 0x36db66a503127269a26962882),(617,p 0x36daa525029272289a5922082),(247,p 0x36daa52502527228965922082),(124,p 0x36ba64a5025272269648e1882),(246,p 0x36aa64a5025272259648e1882),(124,p 0x16b58b10840a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step1027 : Forces 14 118 6 [1,0,0,0,0,0,0,3,5,0,0,4,2] [] Required := by
  refine priced 9999 [(156,p 0x36d9aa48d520aaa9a269a3082),(365,p 0x36d9aa48d520aa69a26962882),(156,p 0x36d9aa48d520aa699a6962882),(208,p 0x36a94a48a5209a26964922082),(157,p 0x6ca52889e69248e1882),(104,p 0x6ca52889a59248e1882),(156,p 0x6ca52889a59238e1882),(156,p 0x18c61238a1082),(521,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
