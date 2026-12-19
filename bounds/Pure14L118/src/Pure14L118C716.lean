import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19433 : Forces 14 118 10 [1,4,0,0,0,0,7,0,0,3,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step36723 : Forces 14 118 11 [1,4,9,0,0,0,7,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step36724 : Forces 14 118 11 [1,4,9,10,0,0,7,0,0,3,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd9ab51554941c89e3148)] ?_
  decide +kernel

theorem step69667 : Forces 14 118 12 [1,4,9,0,10,0,7,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69668 : Forces 14 118 12 [1,4,9,11,10,0,7,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step116071 : Forces 14 118 13 [1,4,9,0,10,11,7,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116072 : Forces 14 118 13 [1,4,9,12,10,11,7,0,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step178005 : Forces 14 118 16 [1,4,9,0,10,11,7,12,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178006 : Forces 14 118 16 [1,4,9,15,10,11,7,12,0,3,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step178007 : Forces 14 118 16 [1,4,9,0,10,11,7,12,15,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step178008 : Forces 14 118 16 [1,4,9,0,10,11,7,12,0,3,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step169042 : Forces 14 118 15 [1,4,9,0,10,11,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178007⟩, True.intro⟩, step178008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151683 : Forces 14 118 14 [1,4,9,0,10,11,7,12,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169042
  decide +kernel

theorem step116073 : Forces 14 118 13 [1,4,9,0,10,11,7,12,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151683
  decide +kernel

theorem step116074 : Forces 14 118 13 [1,4,9,0,10,11,7,0,12,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290710830841468a41852082902),(1,p 0x4210)] ?_
  decide +kernel

theorem step116075 : Forces 14 118 13 [1,4,9,0,10,11,7,0,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step69669 : Forces 14 118 12 [1,4,9,0,10,11,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116073⟩, step116074⟩, True.intro⟩, step116075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116076 : Forces 14 118 13 [1,4,9,0,10,0,7,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116077 : Forces 14 118 13 [1,4,9,12,10,0,7,11,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step178009 : Forces 14 118 16 [1,4,9,0,10,12,7,11,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178010 : Forces 14 118 16 [1,4,9,15,10,12,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step178011 : Forces 14 118 16 [1,4,9,0,10,12,7,11,15,3,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step178012 : Forces 14 118 16 [1,4,9,0,10,12,7,11,0,3,15,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step169043 : Forces 14 118 15 [1,4,9,0,10,12,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178011⟩, True.intro⟩, step178012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151684 : Forces 14 118 14 [1,4,9,0,10,12,7,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169043
  decide +kernel

theorem step116078 : Forces 14 118 13 [1,4,9,0,10,12,7,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151684
  decide +kernel

theorem step116079 : Forces 14 118 13 [1,4,9,0,10,0,7,11,12,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116080 : Forces 14 118 13 [1,4,9,0,10,0,7,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69670 : Forces 14 118 12 [1,4,9,0,10,0,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116077⟩, True.intro⟩, step116078⟩, True.intro⟩, True.intro⟩, step116079⟩, True.intro⟩, step116080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69671 : Forces 14 118 12 [1,4,9,0,10,0,7,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69672 : Forces 14 118 12 [1,4,9,0,10,0,7,0,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36725 : Forces 14 118 11 [1,4,9,0,10,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69668⟩, True.intro⟩, step69669⟩, True.intro⟩, step69670⟩, step69671⟩, True.intro⟩, step69672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69673 : Forces 14 118 12 [1,4,9,0,0,10,7,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69674 : Forces 14 118 12 [1,4,9,11,0,10,7,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(61,p 0x366ad46d529071483111ca40e51862883142),(60,p 0x366ad46d529071083111ca40c51852882942),(121,p 0x366ad45d529071083111ca40c51852882942),(61,p 0x366ad45d5290710830f1ca40c51852882942),(1030,p 0xd9ab51754a41c420c3c62902946),(61,p 0xd9ab51754841c420c3c62902946)] ?_
  decide +kernel

theorem step116081 : Forces 14 118 13 [1,4,9,0,11,10,7,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116082 : Forces 14 118 13 [1,4,9,12,11,10,7,0,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step178013 : Forces 14 118 16 [1,4,9,0,11,10,7,12,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178014 : Forces 14 118 16 [1,4,9,15,11,10,7,12,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step183576 : Forces 14 118 17 [1,4,9,0,11,10,7,12,15,3,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183577 : Forces 14 118 17 [1,4,9,16,11,10,7,12,15,3,0,6,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183578 : Forces 14 118 17 [1,4,9,0,11,10,7,12,15,3,16,6,2] [] Required := by
  refine collision 7 9 9 13 27 ?_
  decide +kernel

theorem step178015 : Forces 14 118 16 [1,4,9,0,11,10,7,12,15,3,0,6,2] [] Required := by
  refine splitGap ?_ step183576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178016 : Forces 14 118 16 [1,4,9,0,11,10,7,12,0,3,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step169044 : Forces 14 118 15 [1,4,9,0,11,10,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178015⟩, True.intro⟩, step178016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151685 : Forces 14 118 14 [1,4,9,0,11,10,7,12,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169044
  decide +kernel

theorem step116083 : Forces 14 118 13 [1,4,9,0,11,10,7,12,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151685
  decide +kernel

theorem step116084 : Forces 14 118 13 [1,4,9,0,11,10,7,0,12,3,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step116085 : Forces 14 118 13 [1,4,9,0,11,10,7,0,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step69675 : Forces 14 118 12 [1,4,9,0,11,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116083⟩, step116084⟩, True.intro⟩, step116085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116086 : Forces 14 118 13 [1,4,9,0,0,10,7,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116087 : Forces 14 118 13 [1,4,9,12,0,10,7,11,0,3,0,6,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab515292814938f18a40a51852882942),(1334,p 0x1b356a2a525025271e3148),(666,p 0xa4a4294a)] ?_
  decide +kernel

theorem step178017 : Forces 14 118 16 [1,4,9,0,12,10,7,11,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178018 : Forces 14 118 16 [1,4,9,15,12,10,7,11,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step178019 : Forces 14 118 16 [1,4,9,0,12,10,7,11,15,3,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step178020 : Forces 14 118 16 [1,4,9,0,12,10,7,11,0,3,15,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step169045 : Forces 14 118 15 [1,4,9,0,12,10,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178019⟩, True.intro⟩, step178020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151686 : Forces 14 118 14 [1,4,9,0,12,10,7,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169045
  decide +kernel

theorem step116088 : Forces 14 118 13 [1,4,9,0,12,10,7,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151686
  decide +kernel

theorem step116089 : Forces 14 118 13 [1,4,9,0,0,10,7,11,12,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d682278c41852082902),(370,p 0x366ad42d691e58841842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step116090 : Forces 14 118 13 [1,4,9,0,0,10,7,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69676 : Forces 14 118 12 [1,4,9,0,0,10,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116087⟩, step116088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116089⟩, True.intro⟩, step116090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69677 : Forces 14 118 12 [1,4,9,0,0,10,7,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69678 : Forces 14 118 12 [1,4,9,0,0,10,7,0,0,3,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36726 : Forces 14 118 11 [1,4,9,0,0,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69674⟩, step69675⟩, True.intro⟩, True.intro⟩, step69676⟩, step69677⟩, True.intro⟩, step69678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36727 : Forces 14 118 11 [1,4,9,0,0,0,7,10,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step36728 : Forces 14 118 11 [1,4,9,0,0,0,7,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36729 : Forces 14 118 11 [1,4,9,0,0,0,7,0,0,3,10,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step19434 : Forces 14 118 10 [1,4,9,0,0,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36724⟩, step36725⟩, step36726⟩, True.intro⟩, step36727⟩, step36728⟩, True.intro⟩, step36729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19435 : Forces 14 118 10 [1,4,0,9,0,0,7,0,0,3,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step36730 : Forces 14 118 11 [1,4,0,0,9,0,7,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69679 : Forces 14 118 12 [1,4,10,0,9,0,7,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69680 : Forces 14 118 12 [1,4,10,11,9,0,7,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step116091 : Forces 14 118 13 [1,4,10,0,9,11,7,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116092 : Forces 14 118 13 [1,4,10,12,9,11,7,0,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step151687 : Forces 14 118 14 [1,4,10,0,9,11,7,12,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151688 : Forces 14 118 14 [1,4,10,13,9,11,7,12,0,3,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step185777 : Forces 14 118 18 [1,4,10,0,9,11,7,12,13,3,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185778 : Forces 14 118 18 [1,4,10,17,9,11,7,12,13,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step185779 : Forces 14 118 18 [1,4,10,0,9,11,7,12,13,3,17,6,2] [] Required := by
  refine collision 7 9 10 13 25 ?_
  decide +kernel

theorem step183579 : Forces 14 118 17 [1,4,10,0,9,11,7,12,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step185777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178021 : Forces 14 118 16 [1,4,10,0,9,11,7,12,13,3,0,6,2] [] Required := by
  refine advance 8 10 ?_ step183579
  decide +kernel

theorem step169046 : Forces 14 118 15 [1,4,10,0,9,11,7,12,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step178021
  decide +kernel

theorem step151689 : Forces 14 118 14 [1,4,10,0,9,11,7,12,13,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step169046
  decide +kernel

theorem step151690 : Forces 14 118 14 [1,4,10,0,9,11,7,12,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step116093 : Forces 14 118 13 [1,4,10,0,9,11,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151689⟩, True.intro⟩, step151690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116094 : Forces 14 118 13 [1,4,10,0,9,11,7,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116095 : Forces 14 118 13 [1,4,10,0,9,11,7,0,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69681 : Forces 14 118 12 [1,4,10,0,9,11,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116093⟩, step116094⟩, True.intro⟩, step116095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116096 : Forces 14 118 13 [1,4,10,0,9,0,7,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116097 : Forces 14 118 13 [1,4,10,12,9,0,7,11,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step151691 : Forces 14 118 14 [1,4,10,0,9,12,7,11,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151692 : Forces 14 118 14 [1,4,10,13,9,12,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step151693 : Forces 14 118 14 [1,4,10,0,9,12,7,11,13,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a078a41852082902)] ?_
  decide +kernel

theorem step151694 : Forces 14 118 14 [1,4,10,0,9,12,7,11,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116098 : Forces 14 118 13 [1,4,10,0,9,12,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151693⟩, True.intro⟩, step151694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116099 : Forces 14 118 13 [1,4,10,0,9,0,7,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116100 : Forces 14 118 13 [1,4,10,0,9,0,7,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69682 : Forces 14 118 12 [1,4,10,0,9,0,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116097⟩, True.intro⟩, step116098⟩, True.intro⟩, True.intro⟩, step116099⟩, True.intro⟩, step116100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69683 : Forces 14 118 12 [1,4,10,0,9,0,7,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69684 : Forces 14 118 12 [1,4,10,0,9,0,7,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36731 : Forces 14 118 11 [1,4,10,0,9,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69680⟩, True.intro⟩, step69681⟩, True.intro⟩, step69682⟩, step69683⟩, True.intro⟩, step69684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36732 : Forces 14 118 11 [1,4,0,10,9,0,7,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x6cd5a8dae520e4c8314398834518828c2),(323,p 0x6cd5a8caa520e44831439882c518828c2),(161,p 0x366ad455121071e398a24318818c2)] ?_
  decide +kernel

theorem step69685 : Forces 14 118 12 [1,4,0,0,9,10,7,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step116101 : Forces 14 118 13 [1,4,11,0,9,10,7,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116102 : Forces 14 118 13 [1,4,11,12,9,10,7,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step116103 : Forces 14 118 13 [1,4,11,0,9,10,7,12,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116104 : Forces 14 118 13 [1,4,11,0,9,10,7,0,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116105 : Forces 14 118 13 [1,4,11,0,9,10,7,0,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69686 : Forces 14 118 12 [1,4,11,0,9,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116103⟩, step116104⟩, True.intro⟩, step116105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69687 : Forces 14 118 12 [1,4,0,11,9,10,7,0,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step116106 : Forces 14 118 13 [1,4,0,0,9,10,7,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116107 : Forces 14 118 13 [1,4,12,0,9,10,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step116108 : Forces 14 118 13 [1,4,0,12,9,10,7,11,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step116109 : Forces 14 118 13 [1,4,0,0,9,10,7,11,12,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step116110 : Forces 14 118 13 [1,4,0,0,9,10,7,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69688 : Forces 14 118 12 [1,4,0,0,9,10,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116107⟩, step116108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116109⟩, True.intro⟩, step116110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69689 : Forces 14 118 12 [1,4,0,0,9,10,7,0,11,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step69690 : Forces 14 118 12 [1,4,0,0,9,10,7,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step36733 : Forces 14 118 11 [1,4,0,0,9,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69686⟩, step69687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69688⟩, step69689⟩, True.intro⟩, step69690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69691 : Forces 14 118 12 [1,4,0,0,9,0,7,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step116111 : Forces 14 118 13 [1,4,11,0,9,0,7,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116112 : Forces 14 118 13 [1,4,11,12,9,0,7,10,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step151695 : Forces 14 118 14 [1,4,11,0,9,12,7,10,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151696 : Forces 14 118 14 [1,4,11,13,9,12,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step151697 : Forces 14 118 14 [1,4,11,0,9,12,7,10,13,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151698 : Forces 14 118 14 [1,4,11,0,9,12,7,10,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116113 : Forces 14 118 13 [1,4,11,0,9,12,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151697⟩, True.intro⟩, step151698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116114 : Forces 14 118 13 [1,4,11,0,9,0,7,10,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116115 : Forces 14 118 13 [1,4,11,0,9,0,7,10,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69692 : Forces 14 118 12 [1,4,11,0,9,0,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116112⟩, True.intro⟩, step116113⟩, True.intro⟩, True.intro⟩, step116114⟩, True.intro⟩, step116115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69693 : Forces 14 118 12 [1,4,0,11,9,0,7,10,0,3,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cb4a0524e448314398834518828c2),(541,p 0x366ad46cb4a0524e44831439882c518828c2),(270,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step116116 : Forces 14 118 13 [1,4,0,0,9,11,7,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116117 : Forces 14 118 13 [1,4,12,0,9,11,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step116118 : Forces 14 118 13 [1,4,0,12,9,11,7,10,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step116119 : Forces 14 118 13 [1,4,0,0,9,11,7,10,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step116120 : Forces 14 118 13 [1,4,0,0,9,11,7,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69694 : Forces 14 118 12 [1,4,0,0,9,11,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116117⟩, step116118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116119⟩, True.intro⟩, step116120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69695 : Forces 14 118 12 [1,4,0,0,9,0,7,10,11,3,0,6,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69696 : Forces 14 118 12 [1,4,0,0,9,0,7,10,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step36734 : Forces 14 118 11 [1,4,0,0,9,0,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69692⟩, step69693⟩, True.intro⟩, step69694⟩, True.intro⟩, True.intro⟩, step69695⟩, True.intro⟩, step69696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36735 : Forces 14 118 11 [1,4,0,0,9,0,7,0,10,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step36736 : Forces 14 118 11 [1,4,0,0,9,0,7,0,0,3,10,6,2] [] Required := by
  refine priced 9999 [(882,p 0x1b5ca41c890628f2c518828c2),(294,p 0x154c841c78c628b24318818c2),(295,p 0x1344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19436 : Forces 14 118 10 [1,4,0,0,9,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36731⟩, step36732⟩, True.intro⟩, step36733⟩, True.intro⟩, step36734⟩, step36735⟩, True.intro⟩, step36736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36737 : Forces 14 118 11 [1,4,0,0,0,9,7,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step69697 : Forces 14 118 12 [1,4,10,0,0,9,7,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69698 : Forces 14 118 12 [1,4,10,11,0,9,7,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(61,p 0x366ad46d529071483111ca40e51862883142),(60,p 0x366ad46d529071083111ca40c51852882942),(121,p 0x366ad45d529071083111ca40c51852882942),(61,p 0x366ad45d5290710830f1ca40c51852882942),(1030,p 0xd9ab51754a41c420c3c62902946),(61,p 0xd9ab51754841c420c3c62902946)] ?_
  decide +kernel

theorem step116121 : Forces 14 118 13 [1,4,10,0,11,9,7,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116122 : Forces 14 118 13 [1,4,10,12,11,9,7,0,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step151699 : Forces 14 118 14 [1,4,10,0,11,9,7,12,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151700 : Forces 14 118 14 [1,4,10,13,11,9,7,12,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step151701 : Forces 14 118 14 [1,4,10,0,11,9,7,12,13,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step151702 : Forces 14 118 14 [1,4,10,0,11,9,7,12,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step116123 : Forces 14 118 13 [1,4,10,0,11,9,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151701⟩, True.intro⟩, step151702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116124 : Forces 14 118 13 [1,4,10,0,11,9,7,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116125 : Forces 14 118 13 [1,4,10,0,11,9,7,0,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69699 : Forces 14 118 12 [1,4,10,0,11,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116123⟩, step116124⟩, True.intro⟩, step116125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116126 : Forces 14 118 13 [1,4,10,0,0,9,7,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116127 : Forces 14 118 13 [1,4,10,12,0,9,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step151703 : Forces 14 118 14 [1,4,10,0,12,9,7,11,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151704 : Forces 14 118 14 [1,4,10,13,12,9,7,11,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step151705 : Forces 14 118 14 [1,4,10,0,12,9,7,11,13,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step151706 : Forces 14 118 14 [1,4,10,0,12,9,7,11,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116128 : Forces 14 118 13 [1,4,10,0,12,9,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151705⟩, True.intro⟩, step151706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116129 : Forces 14 118 13 [1,4,10,0,0,9,7,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116130 : Forces 14 118 13 [1,4,10,0,0,9,7,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69700 : Forces 14 118 12 [1,4,10,0,0,9,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116127⟩, step116128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116129⟩, True.intro⟩, step116130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69701 : Forces 14 118 12 [1,4,10,0,0,9,7,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69702 : Forces 14 118 12 [1,4,10,0,0,9,7,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36738 : Forces 14 118 11 [1,4,10,0,0,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69698⟩, step69699⟩, True.intro⟩, True.intro⟩, step69700⟩, step69701⟩, True.intro⟩, step69702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69703 : Forces 14 118 12 [1,4,0,10,0,9,7,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step69704 : Forces 14 118 12 [1,4,11,10,0,9,7,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69705 : Forces 14 118 12 [1,4,0,10,11,9,7,0,0,3,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x1b356a36a948388418420a2c518828c2),(1,p 0x1b356a32a948388418420a2c518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step69706 : Forces 14 118 12 [1,4,0,10,0,9,7,11,0,3,0,6,2] [] Required := by
  refine priced 10003 [(175,p 0x366ad46cb4a0524e292622394834518828c2),(176,p 0x366ad46ca4a0524e29262239482c518828c2),(351,p 0x1b356a2e525029272239482c418820c2),(702,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69707 : Forces 14 118 12 [1,4,0,10,0,9,7,0,11,3,0,6,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step69708 : Forces 14 118 12 [1,4,0,10,0,9,7,0,0,3,11,6,2] [] Required := by
  refine priced 10002 [(476,p 0xdaa520e21061e314824418820c2),(119,p 0xbaa4a0e21061e314824418820c2),(953,p 0xaaa4a0e21061e314824418820c2),(119,p 0x55121071e314824418820c2)] ?_
  decide +kernel

theorem step36739 : Forces 14 118 11 [1,4,0,10,0,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69704⟩, True.intro⟩, step69705⟩, True.intro⟩, True.intro⟩, step69706⟩, step69707⟩, True.intro⟩, step69708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69709 : Forces 14 118 12 [1,4,0,0,10,9,7,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69710 : Forces 14 118 12 [1,4,11,0,10,9,7,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69711 : Forces 14 118 12 [1,4,0,11,10,9,7,0,0,3,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x1b356a36a948388418420a2c518828c2),(1,p 0x1b356a32a948388418420a2c518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step116131 : Forces 14 118 13 [1,4,0,0,10,9,7,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116132 : Forces 14 118 13 [1,4,12,0,10,9,7,11,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step116133 : Forces 14 118 13 [1,4,0,12,10,9,7,11,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step116134 : Forces 14 118 13 [1,4,0,0,10,9,7,11,12,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step116135 : Forces 14 118 13 [1,4,0,0,10,9,7,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69712 : Forces 14 118 12 [1,4,0,0,10,9,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116132⟩, step116133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116134⟩, True.intro⟩, step116135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69713 : Forces 14 118 12 [1,4,0,0,10,9,7,0,11,3,0,6,2] [] Required := by
  refine priced 10002 [(426,p 0x366ad435692e520e290610828f2c518828c2),(425,p 0x366ad435692a520e250610828f2c518828c2),(213,p 0x1b356a1ab495290710830d2c418820c2)] ?_
  decide +kernel

theorem step69714 : Forces 14 118 12 [1,4,0,0,10,9,7,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step36740 : Forces 14 118 11 [1,4,0,0,10,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69710⟩, step69711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69712⟩, step69713⟩, True.intro⟩, step69714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69715 : Forces 14 118 12 [1,4,0,0,0,9,7,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step69716 : Forces 14 118 12 [1,4,11,0,0,9,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69717 : Forces 14 118 12 [1,4,0,11,0,9,7,10,0,3,0,6,2] [] Required := by
  refine priced 10003 [(175,p 0x366ad46cb4a0524e292622394834518828c2),(176,p 0x366ad46ca4a0524e29262239482c518828c2),(351,p 0x1b356a2e525029272239482c418820c2),(702,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step116136 : Forces 14 118 13 [1,4,0,0,11,9,7,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116137 : Forces 14 118 13 [1,4,12,0,11,9,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step116138 : Forces 14 118 13 [1,4,0,12,11,9,7,10,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step116139 : Forces 14 118 13 [1,4,0,0,11,9,7,10,12,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step116140 : Forces 14 118 13 [1,4,0,0,11,9,7,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69718 : Forces 14 118 12 [1,4,0,0,11,9,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116137⟩, step116138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116139⟩, True.intro⟩, step116140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69719 : Forces 14 118 12 [1,4,0,0,0,9,7,10,11,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step69720 : Forces 14 118 12 [1,4,0,0,0,9,7,10,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step36741 : Forces 14 118 11 [1,4,0,0,0,9,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69716⟩, step69717⟩, step69718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69719⟩, True.intro⟩, step69720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36742 : Forces 14 118 11 [1,4,0,0,0,9,7,0,10,3,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x6cd5a86ad25ca41c520c44f34518828c2),(1,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(1,p 0x6cd5a86ad254a41c420c3cd24418820c2),(1,p 0x5cb5a842103491c318818c2)] ?_
  decide +kernel

theorem step36743 : Forces 14 118 11 [1,4,0,0,0,9,7,0,0,3,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step19437 : Forces 14 118 10 [1,4,0,0,0,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36738⟩, step36739⟩, step36740⟩, True.intro⟩, True.intro⟩, step36741⟩, step36742⟩, True.intro⟩, step36743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19438 : Forces 14 118 10 [1,4,0,0,0,0,7,9,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step19439 : Forces 14 118 10 [1,4,0,0,0,0,7,0,9,3,0,6,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step19440 : Forces 14 118 10 [1,4,0,0,0,0,7,0,0,3,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x36b94839144d2c418820c2),(3,p 0x2a890838f34b1c318818c2)] ?_
  decide +kernel

theorem step10286 : Forces 14 118 9 [1,4,0,0,0,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step19433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19434⟩, step19435⟩, step19436⟩, step19437⟩, True.intro⟩, step19438⟩, step19439⟩, True.intro⟩, step19440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4388 : Forces 14 118 8 [1,4,0,0,0,0,7,0,0,3,0,6,2] [] Required := by
  refine advance 11 13 ?_ step10286
  decide +kernel

end Pure14L118
