import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32946 : Forces 14 118 11 [1,3,0,0,9,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62712 : Forces 14 118 12 [1,3,10,0,9,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step62713 : Forces 14 118 12 [1,3,10,11,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db29492a4a0e4473143188)] ?_
  decide +kernel

theorem step108793 : Forces 14 118 13 [1,3,10,0,9,11,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108794 : Forces 14 118 13 [1,3,10,12,9,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108795 : Forces 14 118 13 [1,3,10,0,9,11,8,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step177053 : Forces 14 118 16 [1,3,10,0,9,11,8,0,6,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177054 : Forces 14 118 16 [1,3,10,15,9,11,8,0,6,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step182849 : Forces 14 118 17 [1,3,10,0,9,11,8,15,6,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182850 : Forces 14 118 17 [1,3,10,16,9,11,8,15,6,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182851 : Forces 14 118 17 [1,3,10,0,9,11,8,15,6,12,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177055 : Forces 14 118 16 [1,3,10,0,9,11,8,15,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step182849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177056 : Forces 14 118 16 [1,3,10,0,9,11,8,0,6,12,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step167054 : Forces 14 118 15 [1,3,10,0,9,11,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step177053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177055⟩, True.intro⟩, True.intro⟩, step177056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147989 : Forces 14 118 14 [1,3,10,0,9,11,8,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167054
  decide +kernel

theorem step108796 : Forces 14 118 13 [1,3,10,0,9,11,8,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147989
  decide +kernel

theorem step108797 : Forces 14 118 13 [1,3,10,0,9,11,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62714 : Forces 14 118 12 [1,3,10,0,9,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108795⟩, True.intro⟩, step108796⟩, step108797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108798 : Forces 14 118 13 [1,3,10,0,9,0,8,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step108799 : Forces 14 118 13 [1,3,10,12,9,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step177057 : Forces 14 118 16 [1,3,10,0,9,12,8,11,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step177058 : Forces 14 118 16 [1,3,10,15,9,12,8,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step177059 : Forces 14 118 16 [1,3,10,0,9,12,8,11,6,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177060 : Forces 14 118 16 [1,3,10,0,9,12,8,11,6,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167055 : Forces 14 118 15 [1,3,10,0,9,12,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step177057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177059⟩, step177060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147990 : Forces 14 118 14 [1,3,10,0,9,12,8,11,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167055
  decide +kernel

theorem step108800 : Forces 14 118 13 [1,3,10,0,9,12,8,11,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147990
  decide +kernel

theorem step108801 : Forces 14 118 13 [1,3,10,0,9,0,8,11,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step108802 : Forces 14 118 13 [1,3,10,0,9,0,8,11,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62715 : Forces 14 118 12 [1,3,10,0,9,0,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108799⟩, True.intro⟩, step108800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108801⟩, step108802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108803 : Forces 14 118 13 [1,3,10,0,9,0,8,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step108804 : Forces 14 118 13 [1,3,10,12,9,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step177061 : Forces 14 118 16 [1,3,10,0,9,12,8,0,6,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177062 : Forces 14 118 16 [1,3,10,15,9,12,8,0,6,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step177063 : Forces 14 118 16 [1,3,10,0,9,12,8,15,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step177064 : Forces 14 118 16 [1,3,10,0,9,12,8,0,6,11,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167056 : Forces 14 118 15 [1,3,10,0,9,12,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step177061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177063⟩, True.intro⟩, True.intro⟩, step177064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147991 : Forces 14 118 14 [1,3,10,0,9,12,8,0,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167056
  decide +kernel

theorem step108805 : Forces 14 118 13 [1,3,10,0,9,12,8,0,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147991
  decide +kernel

theorem step177065 : Forces 14 118 16 [1,3,10,0,9,0,8,12,6,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177066 : Forces 14 118 16 [1,3,10,15,9,0,8,12,6,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182852 : Forces 14 118 17 [1,3,10,0,9,15,8,12,6,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182853 : Forces 14 118 17 [1,3,10,16,9,15,8,12,6,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step182854 : Forces 14 118 17 [1,3,10,0,9,15,8,12,6,11,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step177067 : Forces 14 118 16 [1,3,10,0,9,15,8,12,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step182852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177068 : Forces 14 118 16 [1,3,10,0,9,0,8,12,6,11,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step167057 : Forces 14 118 15 [1,3,10,0,9,0,8,12,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step177065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177066⟩, True.intro⟩, step177067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147992 : Forces 14 118 14 [1,3,10,0,9,0,8,12,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167057
  decide +kernel

theorem step108806 : Forces 14 118 13 [1,3,10,0,9,0,8,12,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147992
  decide +kernel

theorem step108807 : Forces 14 118 13 [1,3,10,0,9,0,8,0,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62716 : Forces 14 118 12 [1,3,10,0,9,0,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108804⟩, True.intro⟩, step108805⟩, True.intro⟩, step108806⟩, True.intro⟩, True.intro⟩, step108807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62717 : Forces 14 118 12 [1,3,10,0,9,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32947 : Forces 14 118 11 [1,3,10,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62713⟩, True.intro⟩, step62714⟩, True.intro⟩, step62715⟩, True.intro⟩, step62716⟩, step62717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62718 : Forces 14 118 12 [1,3,0,10,9,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62719 : Forces 14 118 12 [1,3,11,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db29492a4a0e4473143188)] ?_
  decide +kernel

theorem step62720 : Forces 14 118 12 [1,3,0,10,9,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step62721 : Forces 14 118 12 [1,3,0,10,9,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step62722 : Forces 14 118 12 [1,3,0,10,9,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108808 : Forces 14 118 13 [1,3,0,10,9,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108809 : Forces 14 118 13 [1,3,12,10,9,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147993 : Forces 14 118 14 [1,3,0,10,9,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147994 : Forces 14 118 14 [1,3,13,10,9,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147995 : Forces 14 118 14 [1,3,0,10,9,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147996 : Forces 14 118 14 [1,3,0,10,9,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step108810 : Forces 14 118 13 [1,3,0,10,9,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147995⟩, True.intro⟩, step147996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108811 : Forces 14 118 13 [1,3,0,10,9,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108812 : Forces 14 118 13 [1,3,0,10,9,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62723 : Forces 14 118 12 [1,3,0,10,9,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108809⟩, True.intro⟩, True.intro⟩, step108810⟩, True.intro⟩, step108811⟩, True.intro⟩, step108812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32948 : Forces 14 118 11 [1,3,0,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62719⟩, True.intro⟩, True.intro⟩, step62720⟩, True.intro⟩, step62721⟩, True.intro⟩, step62722⟩, step62723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62724 : Forces 14 118 12 [1,3,0,0,9,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step108813 : Forces 14 118 13 [1,3,11,0,9,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108814 : Forces 14 118 13 [1,3,11,12,9,10,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step108815 : Forces 14 118 13 [1,3,11,0,9,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108816 : Forces 14 118 13 [1,3,11,0,9,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108817 : Forces 14 118 13 [1,3,11,0,9,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62725 : Forces 14 118 12 [1,3,11,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108815⟩, True.intro⟩, step108816⟩, step108817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108818 : Forces 14 118 13 [1,3,0,11,9,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108819 : Forces 14 118 13 [1,3,12,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step108820 : Forces 14 118 13 [1,3,0,11,9,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108821 : Forces 14 118 13 [1,3,0,11,9,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108822 : Forces 14 118 13 [1,3,0,11,9,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62726 : Forces 14 118 12 [1,3,0,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108820⟩, True.intro⟩, step108821⟩, step108822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62727 : Forces 14 118 12 [1,3,0,0,9,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step108823 : Forces 14 118 13 [1,3,0,0,9,10,8,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step147997 : Forces 14 118 14 [1,3,12,0,9,10,8,0,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step147998 : Forces 14 118 14 [1,3,12,13,9,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step147999 : Forces 14 118 14 [1,3,12,0,9,10,8,13,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step148000 : Forces 14 118 14 [1,3,12,0,9,10,8,0,6,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step108824 : Forces 14 118 13 [1,3,12,0,9,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147999⟩, True.intro⟩, True.intro⟩, step148000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108825 : Forces 14 118 13 [1,3,0,12,9,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108826 : Forces 14 118 13 [1,3,0,0,9,10,8,12,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108827 : Forces 14 118 13 [1,3,0,0,9,10,8,0,6,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62728 : Forces 14 118 12 [1,3,0,0,9,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108824⟩, step108825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108826⟩, True.intro⟩, True.intro⟩, step108827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62729 : Forces 14 118 12 [1,3,0,0,9,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32949 : Forces 14 118 11 [1,3,0,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62725⟩, step62726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62727⟩, True.intro⟩, step62728⟩, step62729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62730 : Forces 14 118 12 [1,3,0,0,9,0,8,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step108828 : Forces 14 118 13 [1,3,11,0,9,0,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step108829 : Forces 14 118 13 [1,3,11,12,9,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x36d96a48a520528e4c83143988),(667,p 0x36d96a48a520528e4473143188),(1000,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step148001 : Forces 14 118 14 [1,3,11,0,9,12,8,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step148002 : Forces 14 118 14 [1,3,11,13,9,12,8,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step148003 : Forces 14 118 14 [1,3,11,0,9,12,8,10,6,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148004 : Forces 14 118 14 [1,3,11,0,9,12,8,10,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108830 : Forces 14 118 13 [1,3,11,0,9,12,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148003⟩, step148004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108831 : Forces 14 118 13 [1,3,11,0,9,0,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step108832 : Forces 14 118 13 [1,3,11,0,9,0,8,10,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step62731 : Forces 14 118 12 [1,3,11,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108829⟩, True.intro⟩, step108830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108831⟩, step108832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108833 : Forces 14 118 13 [1,3,0,11,9,0,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108834 : Forces 14 118 13 [1,3,12,11,9,0,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108835 : Forces 14 118 13 [1,3,0,11,9,12,8,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step108836 : Forces 14 118 13 [1,3,0,11,9,0,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step148005 : Forces 14 118 14 [1,3,0,11,9,0,8,10,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148006 : Forces 14 118 14 [1,3,13,11,9,0,8,10,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step167058 : Forces 14 118 15 [1,3,0,11,9,13,8,10,6,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167059 : Forces 14 118 15 [1,3,14,11,9,13,8,10,6,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step167060 : Forces 14 118 15 [1,3,0,11,9,13,8,10,6,14,12,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step148007 : Forces 14 118 14 [1,3,0,11,9,13,8,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step167058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148008 : Forces 14 118 14 [1,3,0,11,9,0,8,10,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108837 : Forces 14 118 13 [1,3,0,11,9,0,8,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step148005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148006⟩, True.intro⟩, True.intro⟩, step148007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62732 : Forces 14 118 12 [1,3,0,11,9,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108834⟩, True.intro⟩, True.intro⟩, step108835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108836⟩, step108837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108838 : Forces 14 118 13 [1,3,0,0,9,11,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108839 : Forces 14 118 13 [1,3,12,0,9,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step148009 : Forces 14 118 14 [1,3,0,12,9,11,8,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148010 : Forces 14 118 14 [1,3,13,12,9,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step148011 : Forces 14 118 14 [1,3,0,12,9,11,8,10,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148012 : Forces 14 118 14 [1,3,0,12,9,11,8,10,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108840 : Forces 14 118 13 [1,3,0,12,9,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148011⟩, step148012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108841 : Forces 14 118 13 [1,3,0,0,9,11,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step108842 : Forces 14 118 13 [1,3,0,0,9,11,8,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62733 : Forces 14 118 12 [1,3,0,0,9,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108839⟩, step108840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108841⟩, step108842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108843 : Forces 14 118 13 [1,3,0,0,9,0,8,10,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step108844 : Forces 14 118 13 [1,3,12,0,9,0,8,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108845 : Forces 14 118 13 [1,3,0,12,9,0,8,10,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108846 : Forces 14 118 13 [1,3,0,0,9,12,8,10,6,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step108847 : Forces 14 118 13 [1,3,0,0,9,0,8,10,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62734 : Forces 14 118 12 [1,3,0,0,9,0,8,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108844⟩, step108845⟩, True.intro⟩, step108846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62735 : Forces 14 118 12 [1,3,0,0,9,0,8,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32950 : Forces 14 118 11 [1,3,0,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62731⟩, step62732⟩, True.intro⟩, step62733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62734⟩, step62735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62736 : Forces 14 118 12 [1,3,0,0,9,0,8,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step108848 : Forces 14 118 13 [1,3,11,0,9,0,8,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step108849 : Forces 14 118 13 [1,3,11,12,9,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step148013 : Forces 14 118 14 [1,3,11,0,9,12,8,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148014 : Forces 14 118 14 [1,3,11,13,9,12,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148015 : Forces 14 118 14 [1,3,11,0,9,12,8,13,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148016 : Forces 14 118 14 [1,3,11,0,9,12,8,0,6,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108850 : Forces 14 118 13 [1,3,11,0,9,12,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148015⟩, True.intro⟩, True.intro⟩, step148016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148017 : Forces 14 118 14 [1,3,11,0,9,0,8,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step148018 : Forces 14 118 14 [1,3,11,13,9,0,8,12,6,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step185616 : Forces 14 118 18 [1,3,11,0,9,13,8,12,6,10,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185617 : Forces 14 118 18 [1,3,11,17,9,13,8,12,6,10,0,5,2] [] Required := by
  refine collision 2 4 7 10 28 ?_
  decide +kernel

theorem step185618 : Forces 14 118 18 [1,3,11,0,9,13,8,12,6,10,17,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step182855 : Forces 14 118 17 [1,3,11,0,9,13,8,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step185616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177069 : Forces 14 118 16 [1,3,11,0,9,13,8,12,6,10,0,5,2] [] Required := by
  refine advance 8 10 ?_ step182855
  decide +kernel

theorem step167061 : Forces 14 118 15 [1,3,11,0,9,13,8,12,6,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177069
  decide +kernel

theorem step148019 : Forces 14 118 14 [1,3,11,0,9,13,8,12,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167061
  decide +kernel

theorem step148020 : Forces 14 118 14 [1,3,11,0,9,0,8,12,6,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108851 : Forces 14 118 13 [1,3,11,0,9,0,8,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148018⟩, True.intro⟩, step148019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108852 : Forces 14 118 13 [1,3,11,0,9,0,8,0,6,10,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e44731468a41852082902),(1,p 0x2a520e44731458a41852082902),(3,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step62737 : Forces 14 118 12 [1,3,11,0,9,0,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108849⟩, True.intro⟩, step108850⟩, True.intro⟩, step108851⟩, True.intro⟩, True.intro⟩, step108852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62738 : Forces 14 118 12 [1,3,0,11,9,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108853 : Forces 14 118 13 [1,3,0,0,9,11,8,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108854 : Forces 14 118 13 [1,3,12,0,9,11,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108855 : Forces 14 118 13 [1,3,0,12,9,11,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108856 : Forces 14 118 13 [1,3,0,0,9,11,8,12,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108857 : Forces 14 118 13 [1,3,0,0,9,11,8,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62739 : Forces 14 118 12 [1,3,0,0,9,11,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108854⟩, step108855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108856⟩, True.intro⟩, True.intro⟩, step108857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108858 : Forces 14 118 13 [1,3,0,0,9,0,8,11,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step108859 : Forces 14 118 13 [1,3,12,0,9,0,8,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108860 : Forces 14 118 13 [1,3,0,12,9,0,8,11,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108861 : Forces 14 118 13 [1,3,0,0,9,12,8,11,6,10,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step108862 : Forces 14 118 13 [1,3,0,0,9,0,8,11,6,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62740 : Forces 14 118 12 [1,3,0,0,9,0,8,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108859⟩, step108860⟩, True.intro⟩, step108861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62741 : Forces 14 118 12 [1,3,0,0,9,0,8,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32951 : Forces 14 118 11 [1,3,0,0,9,0,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62737⟩, step62738⟩, True.intro⟩, step62739⟩, True.intro⟩, step62740⟩, True.intro⟩, True.intro⟩, step62741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62742 : Forces 14 118 12 [1,3,0,0,9,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62743 : Forces 14 118 12 [1,3,11,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step108863 : Forces 14 118 13 [1,3,0,11,9,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108864 : Forces 14 118 13 [1,3,12,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step108865 : Forces 14 118 13 [1,3,0,11,9,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step108866 : Forces 14 118 13 [1,3,0,11,9,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step108867 : Forces 14 118 13 [1,3,0,11,9,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e4c831439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step62744 : Forces 14 118 12 [1,3,0,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108864⟩, True.intro⟩, True.intro⟩, step108865⟩, True.intro⟩, step108866⟩, True.intro⟩, step108867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108868 : Forces 14 118 13 [1,3,0,0,9,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108869 : Forces 14 118 13 [1,3,12,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148021 : Forces 14 118 14 [1,3,0,12,9,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148022 : Forces 14 118 14 [1,3,13,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148023 : Forces 14 118 14 [1,3,0,12,9,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step148024 : Forces 14 118 14 [1,3,0,12,9,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step108870 : Forces 14 118 13 [1,3,0,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148023⟩, True.intro⟩, step148024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108871 : Forces 14 118 13 [1,3,0,0,9,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step108872 : Forces 14 118 13 [1,3,0,0,9,11,8,0,6,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step62745 : Forces 14 118 12 [1,3,0,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108869⟩, step108870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108871⟩, True.intro⟩, step108872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62746 : Forces 14 118 12 [1,3,0,0,9,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step62747 : Forces 14 118 12 [1,3,0,0,9,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32952 : Forces 14 118 11 [1,3,0,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62743⟩, step62744⟩, True.intro⟩, step62745⟩, True.intro⟩, step62746⟩, True.intro⟩, step62747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17563 : Forces 14 118 10 [1,3,0,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32947⟩, step32948⟩, True.intro⟩, step32949⟩, True.intro⟩, step32950⟩, True.intro⟩, step32951⟩, step32952⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
