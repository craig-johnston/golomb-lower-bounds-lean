import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9741 : Forces 14 118 9 [1,4,0,0,7,0,0,3,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a990628f34518828c2),(2,p 0x366b166d529282688e628d24418820c2),(2,p 0x366b1655325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9742 : Forces 14 118 9 [1,4,8,0,7,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(204,p 0x1b358b36c9694134c831468c41852082902),(612,p 0x1b358b36b9694134c831468a41852082902),(204,p 0x1b358b36b96941344831468a41852082902),(204,p 0x1b358b2e99294113c63142108),(409,p 0x1b358b2e99294113463142108),(102,p 0xd9ac5974c94a089a318a),(204,p 0x366b16553252822318c)] ?_
  decide +kernel

theorem step9743 : Forces 14 118 9 [1,4,0,8,7,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10003 [(171,p 0x1b358b36d9a94174c9314498834618830c2),(171,p 0x1b358b36d9694154c9314418834518828c2),(85,p 0x1b358b36d9694154c8314398834518828c2),(171,p 0x1b358b36c9694154c831439882c518828c2),(428,p 0x1b358b36b94941344831431882c518828c2)] ?_
  decide +kernel

theorem step9744 : Forces 14 118 9 [1,4,0,0,7,8,0,3,0,0,6,0,2] [] Required := by
  refine priced 9999 [(66,p 0x1b358b36d9a941728e612729134618830c2),(460,p 0x1b358b36d9a941524e612729134618830c2),(132,p 0x1b358b36b94941120e610728d2c418820c2),(789,p 0xd9ac5974c94a088e730b1c318818c2),(132,p 0xd9ac5974c94a088e73091c318818c2),(263,p 0xc6305294)] ?_
  decide +kernel

theorem step9745 : Forces 14 118 9 [1,4,0,0,7,0,8,3,0,0,6,0,2] [] Required := by
  refine priced 9999 [(833,p 0x1b358b36c96940a49c990628f2c518828c2),(834,p 0xd9ac5974c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9746 : Forces 14 118 9 [1,4,0,0,7,0,0,3,8,0,6,0,2] [] Required := by
  refine priced 9999 [(244,p 0x1b358b366a9235482e992629134618830c2),(203,p 0x1b358b366a9235482a992629134618830c2),(244,p 0x1b358b366a9235482a992628d2c518828c2),(772,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step9747 : Forces 14 118 9 [1,4,0,0,7,0,0,3,0,8,6,0,2] [] Required := by
  refine priced 10002 [(143,p 0x1b358b1ac51b35282ea92629134518828c2),(857,p 0x1b358b1ac5172d282a890628d2c518828c2),(286,p 0x1b358b1ac51525282288c628b1c318818c2),(1000,p 0xc630318c)] ?_
  decide +kernel

theorem step18854 : Forces 14 118 10 [1,4,0,0,7,0,0,3,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step18855 : Forces 14 118 10 [1,4,9,0,7,0,0,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18856 : Forces 14 118 10 [1,4,0,9,7,0,0,3,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step18857 : Forces 14 118 10 [1,4,0,0,7,9,0,3,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step67509 : Forces 14 118 12 [1,4,0,0,7,0,9,3,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67510 : Forces 14 118 12 [1,4,11,0,7,0,9,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step150840 : Forces 14 118 14 [1,4,0,11,7,0,9,3,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150841 : Forces 14 118 14 [1,4,13,11,7,0,9,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step150842 : Forces 14 118 14 [1,4,0,11,7,13,9,3,0,0,6,8,2] [] Required := by
  refine priced 5001 [(128,p 0x6db35281693894984a4a34618830c2),(385,p 0x36b96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step150843 : Forces 14 118 14 [1,4,0,11,7,0,9,3,13,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step150844 : Forces 14 118 14 [1,4,0,11,7,0,9,3,0,13,6,8,2] [] Required := by
  refine priced 10001 [(182,p 0x6cd4a05a4e4c8314418834518828c2),(363,p 0x64b4a0524e4c831441882c518828c2),(546,p 0x5cb4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step113975 : Forces 14 118 13 [1,4,0,11,7,0,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step150840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150841⟩, True.intro⟩, True.intro⟩, step150842⟩, True.intro⟩, True.intro⟩, step150843⟩, step150844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67511 : Forces 14 118 12 [1,4,0,11,7,0,9,3,0,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step113975
  decide +kernel

theorem step67512 : Forces 14 118 12 [1,4,0,0,7,11,9,3,0,0,6,8,2] [] Required := by
  refine priced 11 [(1,p 0x6d5292812938d24318818c2),(2,p 0x2e992940b1c318818c2),(1,p 0x55325281618c6)] ?_
  decide +kernel

theorem step67513 : Forces 14 118 12 [1,4,0,0,7,0,9,3,11,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step67514 : Forces 14 118 12 [1,4,0,0,7,0,9,3,0,11,6,8,2] [] Required := by
  refine priced 10003 [(233,p 0xd9a940b49c992629134518828c2),(232,p 0xb96940a49c890628d2c518828c2),(698,p 0xb94940949c890628d2c418820c2),(232,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step35536 : Forces 14 118 11 [1,4,0,0,7,0,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step67509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67510⟩, step67511⟩, True.intro⟩, step67512⟩, True.intro⟩, True.intro⟩, step67513⟩, step67514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18858 : Forces 14 118 10 [1,4,0,0,7,0,9,3,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step35536
  decide +kernel

theorem step18859 : Forces 14 118 10 [1,4,0,0,7,0,0,3,9,0,6,8,2] [] Required := by
  refine priced 10003 [(448,p 0x366a9235482e992629134618830c2),(199,p 0x366a9235482e992628d2c518828c2),(945,p 0x294a2268c628b1c318818c2),(50,p 0x4463182108)] ?_
  decide +kernel

theorem step18860 : Forces 14 118 10 [1,4,0,0,7,0,0,3,0,9,6,8,2] [] Required := by
  refine priced 7 [(1,p 0x172d2826890628d2c418820c2)] ?_
  decide +kernel

theorem step9748 : Forces 14 118 9 [1,4,0,0,7,0,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step18854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18855⟩, step18856⟩, True.intro⟩, step18857⟩, step18858⟩, True.intro⟩, step18859⟩, step18860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4112 : Forces 14 118 8 [1,4,0,0,7,0,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step9741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9742⟩, step9743⟩, True.intro⟩, step9744⟩, step9745⟩, True.intro⟩, step9746⟩, step9747⟩, True.intro⟩, step9748⟩, True.intro⟩
  decide +kernel

theorem step9749 : Forces 14 118 9 [1,4,0,0,0,7,0,3,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a49cc44f34518828c2),(2,p 0x366b166d529282641cc3cd24418820c2),(2,p 0x366b1655325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9750 : Forces 14 118 9 [1,4,8,0,0,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(161,p 0x1b358b36d9a941728e62668c41862083102),(135,p 0x1b358b36d98941524e62268c41862083102),(282,p 0x1b358b36b96941324e62268c41852082902),(161,p 0x1b358b36b96941320e62268a41842082102),(81,p 0x1b358b2ea94941120e61a58841842082102),(1048,p 0x6cd62cba64a504473986922106)] ?_
  decide +kernel

theorem step18861 : Forces 14 118 10 [1,4,0,8,0,7,0,3,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18862 : Forces 14 118 10 [1,4,9,8,0,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(593,p 0xd9ac59b6cb4a099273111ca40a51852882942),(85,p 0x366b166d72d282649cc3c62902946),(169,p 0x1b358b36b94941324e61e3148),(170,p 0x1b358b36b92941320e61e3148),(593,p 0x1b358b2e99294111ce61a2948),(85,p 0x6cd62c992940739c294a)] ?_
  decide +kernel

theorem step18863 : Forces 14 118 10 [1,4,0,8,9,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b6cb4a0a92730839441c834618830c2),(577,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(193,p 0xd9ac59b5cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step18864 : Forces 14 118 10 [1,4,0,8,0,7,9,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ac59b5cb4a04a4e252622394824418820c2),(185,p 0x6cd62cdaa5250252722394824418820c2),(370,p 0x6cd62cdaa525025271e314824418820c2),(185,p 0x6cd62cba64a5025271e314824418820c2),(371,p 0xd9ac5954c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step18865 : Forces 14 118 10 [1,4,0,8,0,7,0,3,9,0,6,0,2] [] Required := by
  refine priced 10002 [(348,p 0xd9ac59b354918a41524e626414834618830c2),(75,p 0xd9ac59b354916a41324e622394834618830c2),(522,p 0xd9ac59b2d4916a41324e61e314824418820c2),(299,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step18866 : Forces 14 118 10 [1,4,0,8,0,7,0,3,0,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step35537 : Forces 14 118 11 [1,4,0,8,0,7,0,3,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35538 : Forces 14 118 11 [1,4,10,8,0,7,0,3,0,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step35539 : Forces 14 118 11 [1,4,0,8,10,7,0,3,0,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step35540 : Forces 14 118 11 [1,4,0,8,0,7,10,3,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step35541 : Forces 14 118 11 [1,4,0,8,0,7,0,3,10,0,6,9,2] [] Required := by
  refine priced 9997 [(298,p 0x1b35491aa41728e626414834618830c2),(178,p 0x1b35491aa41524e626414834618830c2),(119,p 0x1b2d4914a41324e61a314824418820c2),(595,p 0x17294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step35542 : Forces 14 118 11 [1,4,0,8,0,7,0,3,0,10,6,9,2] [] Required := by
  refine priced 10002 [(1111,p 0xb96941320e622314824418820c2),(556,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step18867 : Forces 14 118 10 [1,4,0,8,0,7,0,3,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step35537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35538⟩, True.intro⟩, step35539⟩, True.intro⟩, step35540⟩, True.intro⟩, step35541⟩, step35542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9751 : Forces 14 118 9 [1,4,0,8,0,7,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step18861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18862⟩, True.intro⟩, step18863⟩, True.intro⟩, step18864⟩, True.intro⟩, step18865⟩, step18866⟩, True.intro⟩, step18867⟩, True.intro⟩
  decide +kernel

theorem step9752 : Forces 14 118 9 [1,4,0,0,8,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 9999 [(66,p 0x1b358b36d9a941728e612729134618830c2),(460,p 0x1b358b36d9a941524e612729134618830c2),(132,p 0x1b358b36b94941120e610728d2c418820c2),(789,p 0xd9ac5974c94a088e730b1c318818c2),(132,p 0xd9ac5974c94a088e73091c318818c2),(263,p 0xc6305294)] ?_
  decide +kernel

theorem step9753 : Forces 14 118 9 [1,4,0,0,0,7,8,3,0,0,6,0,2] [] Required := by
  refine priced 99 [(2,p 0x1b358b36d9a940d49c624c5d344818840c2),(9,p 0xd9ac59b54a4a04a4e3cd24418820c2),(3,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step9754 : Forces 14 118 9 [1,4,0,0,0,7,0,3,8,0,6,0,2] [] Required := by
  refine priced 10005 [(541,p 0x1b358b366a9235482e51cc4d134618830c2),(180,p 0x1b358b2e529229482641cc34d24418820c2),(180,p 0x1b358b2e529229482641cc34b24418820c2),(180,p 0xd9ac58a52841ce3491c318818c2),(270,p 0xd9ac58a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9755 : Forces 14 118 9 [1,4,0,0,0,7,0,3,0,8,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b358b1ac5172d282641cc44d2c418820c2)] ?_
  decide +kernel

theorem step18868 : Forces 14 118 10 [1,4,0,0,0,7,0,3,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step18869 : Forces 14 118 10 [1,4,9,0,0,7,0,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step67515 : Forces 14 118 12 [1,4,0,9,0,7,0,3,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67516 : Forces 14 118 12 [1,4,11,9,0,7,0,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step67517 : Forces 14 118 12 [1,4,0,9,11,7,0,3,0,0,6,8,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd4a0a92730939441c834618830c2),(1,p 0x65325282241cc24318818c2)] ?_
  decide +kernel

theorem step67518 : Forces 14 118 12 [1,4,0,9,0,7,11,3,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step67519 : Forces 14 118 12 [1,4,0,9,0,7,0,3,11,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step67520 : Forces 14 118 12 [1,4,0,9,0,7,0,3,0,11,6,8,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a941728e626414834618830c2),(588,p 0xa94941320e61e314824418820c2),(589,p 0xa94941120e61a314824418818c2)] ?_
  decide +kernel

theorem step35543 : Forces 14 118 11 [1,4,0,9,0,7,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step67515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67516⟩, True.intro⟩, step67517⟩, True.intro⟩, step67518⟩, True.intro⟩, step67519⟩, step67520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18870 : Forces 14 118 10 [1,4,0,9,0,7,0,3,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step35543
  decide +kernel

theorem step18871 : Forces 14 118 10 [1,4,0,0,9,7,0,3,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step18872 : Forces 14 118 10 [1,4,0,0,0,7,9,3,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step67521 : Forces 14 118 12 [1,4,0,0,0,7,0,3,9,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67522 : Forces 14 118 12 [1,4,11,0,0,7,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step150845 : Forces 14 118 14 [1,4,0,11,0,7,0,3,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150846 : Forces 14 118 14 [1,4,13,11,0,7,0,3,9,0,6,8,2] [] Required := by
  refine priced 9997 [(571,p 0xd9aa48d520a9273131ca40c51862883142),(143,p 0x1b2d4916a41324e61a3148),(1429,p 0x14a50839c294a)] ?_
  decide +kernel

theorem step150847 : Forces 14 118 14 [1,4,0,11,13,7,0,3,9,0,6,8,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step150848 : Forces 14 118 14 [1,4,0,11,0,7,13,3,9,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step150849 : Forces 14 118 14 [1,4,0,11,0,7,0,3,9,13,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step113976 : Forces 14 118 13 [1,4,0,11,0,7,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step150845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150846⟩, True.intro⟩, step150847⟩, True.intro⟩, step150848⟩, True.intro⟩, True.intro⟩, step150849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67523 : Forces 14 118 12 [1,4,0,11,0,7,0,3,9,0,6,8,2] [] Required := by
  refine advance 7 9 ?_ step113976
  decide +kernel

theorem step67524 : Forces 14 118 12 [1,4,0,0,11,7,0,3,9,0,6,8,2] [] Required := by
  refine priced 9998 [(545,p 0x1b35491aa41524e612729134618830c2),(182,p 0x1b35491aa41524e612728d34518828c2),(546,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step67525 : Forces 14 118 12 [1,4,0,0,0,7,11,3,9,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step67526 : Forces 14 118 12 [1,4,0,0,0,7,0,3,9,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35544 : Forces 14 118 11 [1,4,0,0,0,7,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step67521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67522⟩, step67523⟩, step67524⟩, True.intro⟩, step67525⟩, True.intro⟩, True.intro⟩, step67526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18873 : Forces 14 118 10 [1,4,0,0,0,7,0,3,9,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step35544
  decide +kernel

theorem step18874 : Forces 14 118 10 [1,4,0,0,0,7,0,3,0,9,6,8,2] [] Required := by
  refine priced 10001 [(83,p 0x1b35282649cc44d34618830c2),(334,p 0x1729282649cc44d24418820c2),(1000,p 0x1729282241cc3cd24418820c2),(333,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9756 : Forces 14 118 9 [1,4,0,0,0,7,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step18868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18869⟩, step18870⟩, step18871⟩, True.intro⟩, step18872⟩, True.intro⟩, step18873⟩, step18874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4113 : Forces 14 118 8 [1,4,0,0,0,7,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step9749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9750⟩, step9751⟩, step9752⟩, True.intro⟩, step9753⟩, True.intro⟩, step9754⟩, step9755⟩, True.intro⟩, step9756⟩, True.intro⟩
  decide +kernel

theorem step9757 : Forces 14 118 9 [1,4,0,0,0,0,7,3,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d2814939344f34518828c2),(2,p 0x366b166d529281293913cd24418820c2),(2,p 0x1b358b2a992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9758 : Forces 14 118 9 [1,4,8,0,0,0,7,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(655,p 0x1b358b36b96940a49c9a268a41852082902),(483,p 0x1b358b36a94940949c89e68841842082102),(103,p 0x1b358b2e992940949c89a58841842082102),(311,p 0xd9ac5974c94a079a2108),(69,p 0xd9ac5954c94a079a2108),(310,p 0xd9ac5954c94a06962108)] ?_
  decide +kernel

theorem step9759 : Forces 14 118 9 [1,4,0,8,0,0,7,3,0,0,6,0,2] [] Required := by
  refine priced 10001 [(111,p 0x1b358b36d98940b49c9a241482c518828c2),(556,p 0x1b358b36c96940a49c9a241482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step9760 : Forces 14 118 9 [1,4,0,0,8,0,7,3,0,0,6,0,2] [] Required := by
  refine priced 9999 [(833,p 0x1b358b36c96940a49c990628f2c518828c2),(834,p 0xd9ac5974c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9761 : Forces 14 118 9 [1,4,0,0,0,8,7,3,0,0,6,0,2] [] Required := by
  refine priced 99 [(2,p 0x1b358b36d9a940d49c624c5d344818840c2),(9,p 0xd9ac59b54a4a04a4e3cd24418820c2),(3,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step9762 : Forces 14 118 9 [1,4,0,0,0,0,7,3,8,0,6,0,2] [] Required := by
  refine priced 10002 [(750,p 0x1b358b366a922d4816a3934cf2c518828c2),(42,p 0x6cd62cb94a49134b24418820c2),(125,p 0x1b358b14a51134b24318818c2),(500,p 0x1b358b14a50f2cb24318818c2),(125,p 0x1b358b14a50f2c91c318818c2),(125,p 0x366b16294a1e59218c6),(166,p 0x1ac6073182108)] ?_
  decide +kernel

theorem step9763 : Forces 14 118 9 [1,4,0,0,0,0,7,3,0,8,6,0,2] [] Required := by
  refine priced 9997 [(208,p 0x1b358b1ac51b312816939344f2c518828c2),(157,p 0x1b358b1ac5172d2814939144d2c418820c2),(52,p 0x1b358b1ac517292812939144d24418820c2),(937,p 0x1b358b1ac51529281293913cd24418820c2),(156,p 0x1b358b1ac51529281293913cb24418820c2),(52,p 0x1b358b1ac51529281293913cb1c318818c2)] ?_
  decide +kernel

theorem step9764 : Forces 14 118 9 [1,4,0,0,0,0,7,3,0,0,6,8,2] [] Required := by
  refine collision 6 8 11 13 10 ?_
  decide +kernel

theorem step4114 : Forces 14 118 8 [1,4,0,0,0,0,7,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step9757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9758⟩, step9759⟩, step9760⟩, step9761⟩, True.intro⟩, True.intro⟩, step9762⟩, step9763⟩, True.intro⟩, step9764⟩, True.intro⟩
  decide +kernel

theorem step4115 : Forces 14 118 8 [1,4,0,0,0,0,0,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(274,p 0x366b166cd5246a905d54d334618830c2),(308,p 0x366b166cd5246a905d34cf34618830c2),(103,p 0x366b166cb5245a904d334d2c418820c2),(753,p 0x6cd62c529444d2c91c318818c2),(35,p 0x6cd62c89a59218c6),(205,p 0x1ac6063182108)] ?_
  decide +kernel

theorem step4116 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,7,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x366b16358a2e5a504d144d2c418820c2)] ?_
  decide +kernel

end Pure14L118
