import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11544 : Forces 14 118 9 [1,0,0,0,0,6,0,4,0,0,7,3,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5054939889e6962882),(2,p 0xdaa52504c839879a4922082),(2,p 0xaa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76911 : Forces 14 118 12 [1,8,0,0,0,6,0,4,0,0,7,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step76912 : Forces 14 118 12 [1,8,11,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a94941120e61a68841842082102),(1,p 0x2a99294111ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step156655 : Forces 14 118 14 [1,8,0,11,0,6,0,4,0,0,7,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step156656 : Forces 14 118 14 [1,8,13,11,0,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92941120e61a2948),(1,p 0x32992941120e61a2948),(2,p 0x94a4294a)] ?_
  decide +kernel

theorem step171807 : Forces 14 118 15 [1,8,0,11,13,6,0,4,0,0,7,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171808 : Forces 14 118 15 [1,8,14,11,13,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x6d525282241cc),(1,p 0x65325282241cc)] ?_
  decide +kernel

theorem step171809 : Forces 14 118 15 [1,8,0,11,13,6,14,4,0,0,7,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step179924 : Forces 14 118 16 [1,8,0,11,13,6,0,4,14,0,7,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179925 : Forces 14 118 16 [1,8,15,11,13,6,0,4,14,0,7,3,2] [] Required := by
  refine collision 0 3 3 5 24 ?_
  decide +kernel

theorem step179926 : Forces 14 118 16 [1,8,0,11,13,6,15,4,14,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step179927 : Forces 14 118 16 [1,8,0,11,13,6,0,4,14,15,7,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step171810 : Forces 14 118 15 [1,8,0,11,13,6,0,4,14,0,7,3,2] [] Required := by
  refine splitGap ?_ step179924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179926⟩, True.intro⟩, True.intro⟩, step179927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171811 : Forces 14 118 15 [1,8,0,11,13,6,0,4,0,14,7,3,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step156657 : Forces 14 118 14 [1,8,0,11,13,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step171807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171809⟩, True.intro⟩, step171810⟩, step171811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156658 : Forces 14 118 14 [1,8,0,11,0,6,13,4,0,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0x6d325281a294824318818c2),(1,p 0x2a992940629418c6)] ?_
  decide +kernel

theorem step156659 : Forces 14 118 14 [1,8,0,11,0,6,0,4,13,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step156660 : Forces 14 118 14 [1,8,0,11,0,6,0,4,0,13,7,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step124797 : Forces 14 118 13 [1,8,0,11,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step156655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156656⟩, True.intro⟩, step156657⟩, True.intro⟩, step156658⟩, True.intro⟩, step156659⟩, step156660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76913 : Forces 14 118 12 [1,8,0,11,0,6,0,4,0,0,7,3,2] [] Required := by
  refine advance 10 13 ?_ step124797
  decide +kernel

theorem step76914 : Forces 14 118 12 [1,8,0,0,11,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b5494a0890730d24318818c2),(1,p 0x194c94a0890730b24318818c2),(1,p 0xaa64a5020e71218c6),(1,p 0x55325281218c6),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step76915 : Forces 14 118 12 [1,8,0,0,0,6,11,4,0,0,7,3,2] [] Required := by
  refine priced 10001 [(526,p 0xdaa4a5034b1c318818c2),(527,p 0xda64a503491c318818c2),(1579,p 0xba64a503491c318818c2),(2105,p 0x154c94a069218c6)] ?_
  decide +kernel

theorem step76916 : Forces 14 118 12 [1,8,0,0,0,6,0,4,11,0,7,3,2] [] Required := by
  refine priced 10000 [(714,p 0x366a9235482649cc44d2c418820c2),(715,p 0x294a2239cc3491c318818c2),(714,p 0x529444739869218c6),(2143,p 0x59218c6)] ?_
  decide +kernel

theorem step76917 : Forces 14 118 12 [1,8,0,0,0,6,0,4,0,11,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc34d1c318818c2),(2,p 0x1325282239cc3491c318818c2),(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step40170 : Forces 14 118 11 [1,8,0,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step76911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76912⟩, step76913⟩, step76914⟩, True.intro⟩, step76915⟩, True.intro⟩, step76916⟩, step76917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21538 : Forces 14 118 10 [1,8,0,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine advance 10 12 ?_ step40170
  decide +kernel

theorem step11545 : Forces 14 118 9 [1,8,0,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step21538
  decide +kernel

theorem step11546 : Forces 14 118 9 [1,0,8,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35282649cc44f18831a3082),(122,p 0x6db2d282649cc44d1883122082),(488,p 0x6d929282649cc44d1883122082),(975,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step21539 : Forces 14 118 10 [1,0,0,8,0,6,0,4,0,0,7,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21540 : Forces 14 118 10 [1,9,0,8,0,6,0,4,0,0,7,3,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step21541 : Forces 14 118 10 [1,0,9,8,0,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 40 [(5,p 0x36b94941324e61e314818a3122082),(1,p 0x36a92941120e61a314814a3122082),(1,p 0x4a521ce70a1082),(1,p 0x25290a1082)] ?_
  decide +kernel

theorem step21542 : Forces 14 118 10 [1,0,0,8,9,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 10001 [(213,p 0x36d9a941524e612728939069a3082),(425,p 0x36d96941324e610728839069a3082),(213,p 0x36d96941324e61072883906962882),(213,p 0xaa64a5044839838a1082),(745,p 0xa1082)] ?_
  decide +kernel

theorem step21543 : Forces 14 118 10 [1,0,0,8,0,6,9,4,0,0,7,3,2] [] Required := by
  refine priced 10003 [(536,p 0x36c94940949c4a4c4472905922082),(893,p 0x1b54a4a04a4e3c62904922082),(357,p 0xaa64a5034529048a1082),(178,p 0x992940529438a1082),(179,p 0x25290a1082)] ?_
  decide +kernel

theorem step21544 : Forces 14 118 10 [1,0,0,8,0,6,0,4,9,0,7,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step21545 : Forces 14 118 10 [1,0,0,8,0,6,0,4,0,9,7,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11547 : Forces 14 118 9 [1,0,0,8,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step21539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21540⟩, step21541⟩, True.intro⟩, step21542⟩, True.intro⟩, step21543⟩, True.intro⟩, step21544⟩, step21545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11548 : Forces 14 118 9 [1,0,0,0,8,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 10002 [(140,p 0x6db35282a49cc24e52269a3082),(267,p 0x6db35282649cc24e52269a3082),(141,p 0x6db35282649cc24e5226962882),(126,p 0x6d525282241cc1ce51a48e1882),(211,p 0x36a92941120e61648e1882),(126,p 0x36992941120e61648e1882),(379,p 0x2a99294111ce61238e1882),(717,p 0x2a4a521ce71238a1082)] ?_
  decide +kernel

theorem step11549 : Forces 14 118 9 [1,0,0,0,0,6,8,4,0,0,7,3,2] [] Required := by
  refine collision 6 8 10 13 12 ?_
  decide +kernel

theorem step11550 : Forces 14 118 9 [1,0,0,0,0,6,0,4,8,0,7,3,2] [] Required := by
  refine collision 7 9 10 13 12 ?_
  decide +kernel

theorem step11551 : Forces 14 118 9 [1,0,0,0,0,6,0,4,0,8,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5044839869a48e1882)] ?_
  decide +kernel

theorem step4864 : Forces 14 118 8 [1,0,0,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step11544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11545⟩, step11546⟩, step11547⟩, step11548⟩, True.intro⟩, step11549⟩, True.intro⟩, step11550⟩, step11551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4865 : Forces 14 118 8 [1,0,0,0,0,0,6,4,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5029272689e6962882),(2,p 0x36daa525025272279a4922082),(2,p 0x1b55325281e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
