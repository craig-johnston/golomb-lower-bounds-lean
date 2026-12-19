import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33107 : Forces 14 118 11 [1,3,0,0,8,0,9,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63192 : Forces 14 118 12 [1,3,10,0,8,0,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step63193 : Forces 14 118 12 [1,3,10,11,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step109763 : Forces 14 118 13 [1,3,10,0,8,11,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step109764 : Forces 14 118 13 [1,3,10,12,8,11,9,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step177181 : Forces 14 118 16 [1,3,10,0,8,11,9,12,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177182 : Forces 14 118 16 [1,3,10,15,8,11,9,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step177183 : Forces 14 118 16 [1,3,10,0,8,11,9,12,15,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177184 : Forces 14 118 16 [1,3,10,0,8,11,9,12,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167415 : Forces 14 118 15 [1,3,10,0,8,11,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177183⟩, True.intro⟩, step177184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148671 : Forces 14 118 14 [1,3,10,0,8,11,9,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167415
  decide +kernel

theorem step109765 : Forces 14 118 13 [1,3,10,0,8,11,9,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148671
  decide +kernel

theorem step177185 : Forces 14 118 16 [1,3,10,0,8,11,9,0,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177186 : Forces 14 118 16 [1,3,10,15,8,11,9,0,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step182991 : Forces 14 118 17 [1,3,10,0,8,11,9,15,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182992 : Forces 14 118 17 [1,3,10,16,8,11,9,15,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step182993 : Forces 14 118 17 [1,3,10,0,8,11,9,15,12,6,16,5,2] [] Required := by
  refine collision 7 9 9 12 27 ?_
  decide +kernel

theorem step177187 : Forces 14 118 16 [1,3,10,0,8,11,9,15,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step182991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177188 : Forces 14 118 16 [1,3,10,0,8,11,9,0,12,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167416 : Forces 14 118 15 [1,3,10,0,8,11,9,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177187⟩, True.intro⟩, True.intro⟩, step177188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148672 : Forces 14 118 14 [1,3,10,0,8,11,9,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167416
  decide +kernel

theorem step109766 : Forces 14 118 13 [1,3,10,0,8,11,9,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148672
  decide +kernel

theorem step109767 : Forces 14 118 13 [1,3,10,0,8,11,9,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63194 : Forces 14 118 12 [1,3,10,0,8,11,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109765⟩, step109766⟩, True.intro⟩, step109767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109768 : Forces 14 118 13 [1,3,10,0,8,0,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step109769 : Forces 14 118 13 [1,3,10,12,8,0,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109770 : Forces 14 118 13 [1,3,10,0,8,12,9,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109771 : Forces 14 118 13 [1,3,10,0,8,0,9,11,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step109772 : Forces 14 118 13 [1,3,10,0,8,0,9,11,0,6,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step63195 : Forces 14 118 12 [1,3,10,0,8,0,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109769⟩, True.intro⟩, step109770⟩, True.intro⟩, True.intro⟩, step109771⟩, True.intro⟩, step109772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109773 : Forces 14 118 13 [1,3,10,0,8,0,9,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step109774 : Forces 14 118 13 [1,3,10,12,8,0,9,0,11,6,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step177189 : Forces 14 118 16 [1,3,10,0,8,12,9,0,11,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177190 : Forces 14 118 16 [1,3,10,15,8,12,9,0,11,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step182994 : Forces 14 118 17 [1,3,10,0,8,12,9,15,11,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182995 : Forces 14 118 17 [1,3,10,16,8,12,9,15,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step182996 : Forces 14 118 17 [1,3,10,0,8,12,9,15,11,6,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step177191 : Forces 14 118 16 [1,3,10,0,8,12,9,15,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step182994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177192 : Forces 14 118 16 [1,3,10,0,8,12,9,0,11,6,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step167417 : Forces 14 118 15 [1,3,10,0,8,12,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step177189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177191⟩, True.intro⟩, True.intro⟩, step177192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148673 : Forces 14 118 14 [1,3,10,0,8,12,9,0,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167417
  decide +kernel

theorem step109775 : Forces 14 118 13 [1,3,10,0,8,12,9,0,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148673
  decide +kernel

theorem step109776 : Forces 14 118 13 [1,3,10,0,8,0,9,12,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step109777 : Forces 14 118 13 [1,3,10,0,8,0,9,0,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63196 : Forces 14 118 12 [1,3,10,0,8,0,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109774⟩, True.intro⟩, step109775⟩, True.intro⟩, step109776⟩, True.intro⟩, True.intro⟩, step109777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63197 : Forces 14 118 12 [1,3,10,0,8,0,9,0,0,6,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step33108 : Forces 14 118 11 [1,3,10,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63193⟩, True.intro⟩, step63194⟩, True.intro⟩, step63195⟩, step63196⟩, True.intro⟩, step63197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33109 : Forces 14 118 11 [1,3,0,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step63198 : Forces 14 118 12 [1,3,0,0,8,10,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step109778 : Forces 14 118 13 [1,3,11,0,8,10,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step109779 : Forces 14 118 13 [1,3,11,12,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step148674 : Forces 14 118 14 [1,3,11,0,8,10,9,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148675 : Forces 14 118 14 [1,3,11,13,8,10,9,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148676 : Forces 14 118 14 [1,3,11,0,8,10,9,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148677 : Forces 14 118 14 [1,3,11,0,8,10,9,12,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step109780 : Forces 14 118 13 [1,3,11,0,8,10,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148676⟩, True.intro⟩, step148677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109781 : Forces 14 118 13 [1,3,11,0,8,10,9,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step109782 : Forces 14 118 13 [1,3,11,0,8,10,9,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63199 : Forces 14 118 12 [1,3,11,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109780⟩, step109781⟩, True.intro⟩, step109782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63200 : Forces 14 118 12 [1,3,0,11,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step109783 : Forces 14 118 13 [1,3,0,0,8,10,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148678 : Forces 14 118 14 [1,3,12,0,8,10,9,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148679 : Forces 14 118 14 [1,3,12,13,8,10,9,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step148680 : Forces 14 118 14 [1,3,12,0,8,10,9,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148681 : Forces 14 118 14 [1,3,12,0,8,10,9,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109784 : Forces 14 118 13 [1,3,12,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148680⟩, True.intro⟩, step148681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109785 : Forces 14 118 13 [1,3,0,12,8,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109786 : Forces 14 118 13 [1,3,0,0,8,10,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step109787 : Forces 14 118 13 [1,3,0,0,8,10,9,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63201 : Forces 14 118 12 [1,3,0,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109784⟩, step109785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109786⟩, True.intro⟩, step109787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109788 : Forces 14 118 13 [1,3,0,0,8,10,9,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step148682 : Forces 14 118 14 [1,3,12,0,8,10,9,0,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148683 : Forces 14 118 14 [1,3,12,13,8,10,9,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step167418 : Forces 14 118 15 [1,3,12,0,8,10,9,13,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167419 : Forces 14 118 15 [1,3,12,14,8,10,9,13,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step167420 : Forces 14 118 15 [1,3,12,0,8,10,9,13,11,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step148684 : Forces 14 118 14 [1,3,12,0,8,10,9,13,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148685 : Forces 14 118 14 [1,3,12,0,8,10,9,0,11,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step109789 : Forces 14 118 13 [1,3,12,0,8,10,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148684⟩, True.intro⟩, True.intro⟩, step148685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109790 : Forces 14 118 13 [1,3,0,12,8,10,9,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step148686 : Forces 14 118 14 [1,3,0,0,8,10,9,12,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step148687 : Forces 14 118 14 [1,3,13,0,8,10,9,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148688 : Forces 14 118 14 [1,3,0,13,8,10,9,12,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148689 : Forces 14 118 14 [1,3,0,0,8,10,9,12,11,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step109791 : Forces 14 118 13 [1,3,0,0,8,10,9,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148687⟩, step148688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109792 : Forces 14 118 13 [1,3,0,0,8,10,9,0,11,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63202 : Forces 14 118 12 [1,3,0,0,8,10,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109789⟩, step109790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109791⟩, True.intro⟩, True.intro⟩, step109792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63203 : Forces 14 118 12 [1,3,0,0,8,10,9,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33110 : Forces 14 118 11 [1,3,0,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63199⟩, step63200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63201⟩, step63202⟩, True.intro⟩, step63203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63204 : Forces 14 118 12 [1,3,0,0,8,0,9,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step109793 : Forces 14 118 13 [1,3,11,0,8,0,9,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step109794 : Forces 14 118 13 [1,3,11,12,8,0,9,10,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step148690 : Forces 14 118 14 [1,3,11,0,8,12,9,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148691 : Forces 14 118 14 [1,3,11,13,8,12,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148692 : Forces 14 118 14 [1,3,11,0,8,12,9,10,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148693 : Forces 14 118 14 [1,3,11,0,8,12,9,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109795 : Forces 14 118 13 [1,3,11,0,8,12,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148692⟩, True.intro⟩, step148693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148694 : Forces 14 118 14 [1,3,11,0,8,0,9,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step148695 : Forces 14 118 14 [1,3,11,13,8,0,9,10,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step148696 : Forces 14 118 14 [1,3,11,0,8,13,9,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step148697 : Forces 14 118 14 [1,3,11,0,8,0,9,10,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109796 : Forces 14 118 13 [1,3,11,0,8,0,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148695⟩, True.intro⟩, step148696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109797 : Forces 14 118 13 [1,3,11,0,8,0,9,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63205 : Forces 14 118 12 [1,3,11,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109794⟩, True.intro⟩, step109795⟩, True.intro⟩, True.intro⟩, step109796⟩, True.intro⟩, step109797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63206 : Forces 14 118 12 [1,3,0,11,8,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step63207 : Forces 14 118 12 [1,3,0,0,8,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step109798 : Forces 14 118 13 [1,3,0,0,8,0,9,10,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step148698 : Forces 14 118 14 [1,3,12,0,8,0,9,10,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step148699 : Forces 14 118 14 [1,3,12,13,8,0,9,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step148700 : Forces 14 118 14 [1,3,12,0,8,13,9,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step148701 : Forces 14 118 14 [1,3,12,0,8,0,9,10,11,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step109799 : Forces 14 118 13 [1,3,12,0,8,0,9,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148699⟩, True.intro⟩, step148700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109800 : Forces 14 118 13 [1,3,0,12,8,0,9,10,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step109801 : Forces 14 118 13 [1,3,0,0,8,12,9,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109802 : Forces 14 118 13 [1,3,0,0,8,0,9,10,11,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63208 : Forces 14 118 12 [1,3,0,0,8,0,9,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109799⟩, step109800⟩, True.intro⟩, step109801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63209 : Forces 14 118 12 [1,3,0,0,8,0,9,10,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step33111 : Forces 14 118 11 [1,3,0,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63205⟩, step63206⟩, True.intro⟩, step63207⟩, True.intro⟩, True.intro⟩, step63208⟩, True.intro⟩, step63209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63210 : Forces 14 118 12 [1,3,0,0,8,0,9,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step109803 : Forces 14 118 13 [1,3,11,0,8,0,9,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step109804 : Forces 14 118 13 [1,3,11,12,8,0,9,0,10,6,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step148702 : Forces 14 118 14 [1,3,11,0,8,12,9,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148703 : Forces 14 118 14 [1,3,11,13,8,12,9,0,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148704 : Forces 14 118 14 [1,3,11,0,8,12,9,13,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148705 : Forces 14 118 14 [1,3,11,0,8,12,9,0,10,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109805 : Forces 14 118 13 [1,3,11,0,8,12,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148704⟩, True.intro⟩, True.intro⟩, step148705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148706 : Forces 14 118 14 [1,3,11,0,8,0,9,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step148707 : Forces 14 118 14 [1,3,11,13,8,0,9,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step148708 : Forces 14 118 14 [1,3,11,0,8,13,9,12,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step148709 : Forces 14 118 14 [1,3,11,0,8,0,9,12,10,6,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step109806 : Forces 14 118 13 [1,3,11,0,8,0,9,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148707⟩, True.intro⟩, step148708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109807 : Forces 14 118 13 [1,3,11,0,8,0,9,0,10,6,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e44731468a41852082902),(1,p 0x2a520e44731458a41852082902),(3,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step63211 : Forces 14 118 12 [1,3,11,0,8,0,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109804⟩, True.intro⟩, step109805⟩, True.intro⟩, step109806⟩, True.intro⟩, True.intro⟩, step109807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63212 : Forces 14 118 12 [1,3,0,11,8,0,9,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step109808 : Forces 14 118 13 [1,3,0,0,8,11,9,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step109809 : Forces 14 118 13 [1,3,12,0,8,11,9,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109810 : Forces 14 118 13 [1,3,0,12,8,11,9,0,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step109811 : Forces 14 118 13 [1,3,0,0,8,11,9,12,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step109812 : Forces 14 118 13 [1,3,0,0,8,11,9,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63213 : Forces 14 118 12 [1,3,0,0,8,11,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109809⟩, step109810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109811⟩, True.intro⟩, True.intro⟩, step109812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109813 : Forces 14 118 13 [1,3,0,0,8,0,9,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step109814 : Forces 14 118 13 [1,3,12,0,8,0,9,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109815 : Forces 14 118 13 [1,3,0,12,8,0,9,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109816 : Forces 14 118 13 [1,3,0,0,8,12,9,11,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109817 : Forces 14 118 13 [1,3,0,0,8,0,9,11,10,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step63214 : Forces 14 118 12 [1,3,0,0,8,0,9,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109814⟩, step109815⟩, True.intro⟩, step109816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63215 : Forces 14 118 12 [1,3,0,0,8,0,9,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33112 : Forces 14 118 11 [1,3,0,0,8,0,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63211⟩, step63212⟩, True.intro⟩, step63213⟩, True.intro⟩, step63214⟩, True.intro⟩, True.intro⟩, step63215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33113 : Forces 14 118 11 [1,3,0,0,8,0,9,0,0,6,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b5ca41c890628f2c518828c2),(666,p 0x154c841c78e628b1c318818c2),(667,p 0x1544841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step17604 : Forces 14 118 10 [1,3,0,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33108⟩, step33109⟩, True.intro⟩, step33110⟩, True.intro⟩, step33111⟩, step33112⟩, True.intro⟩, step33113⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
