import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step116134 : Forces 13 101 11 [1,3,0,0,6,0,0,9,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step184850 : Forces 13 101 12 [1,3,10,0,6,0,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step184851 : Forces 13 101 12 [1,3,10,11,6,0,0,9,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step184852 : Forces 13 101 12 [1,3,10,0,6,11,0,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step272818 : Forces 13 101 13 [1,3,10,0,6,0,11,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272819 : Forces 13 101 13 [1,3,10,12,6,0,11,9,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step434591 : Forces 13 101 16 [1,3,10,0,6,12,11,9,8,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434592 : Forces 13 101 16 [1,3,10,15,6,12,11,9,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step434593 : Forces 13 101 16 [1,3,10,0,6,12,11,9,8,15,2,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409519 : Forces 13 101 15 [1,3,10,0,6,12,11,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step434591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360020 : Forces 13 101 14 [1,3,10,0,6,12,11,9,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409519
  decide +kernel

theorem step272820 : Forces 13 101 13 [1,3,10,0,6,12,11,9,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360020
  decide +kernel

theorem step272821 : Forces 13 101 13 [1,3,10,0,6,0,11,9,8,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step184853 : Forces 13 101 12 [1,3,10,0,6,0,11,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272819⟩, True.intro⟩, step272820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184854 : Forces 13 101 12 [1,3,10,0,6,0,0,9,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116135 : Forces 13 101 11 [1,3,10,0,6,0,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step184850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184851⟩, True.intro⟩, step184852⟩, step184853⟩, True.intro⟩, True.intro⟩, step184854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184855 : Forces 13 101 12 [1,3,0,10,6,0,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184856 : Forces 13 101 12 [1,3,11,10,6,0,0,9,8,0,2,5] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step184857 : Forces 13 101 12 [1,3,0,10,6,11,0,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step272822 : Forces 13 101 13 [1,3,0,10,6,0,11,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272823 : Forces 13 101 13 [1,3,12,10,6,0,11,9,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272824 : Forces 13 101 13 [1,3,0,10,6,12,11,9,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272825 : Forces 13 101 13 [1,3,0,10,6,0,11,9,8,12,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step184858 : Forces 13 101 12 [1,3,0,10,6,0,11,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272823⟩, True.intro⟩, True.intro⟩, step272824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184859 : Forces 13 101 12 [1,3,0,10,6,0,0,9,8,11,2,5] [] Required := by
  refine priced 10003 [(1429,p 0x1344731431882c418820c2),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step116136 : Forces 13 101 11 [1,3,0,10,6,0,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step184855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184856⟩, True.intro⟩, True.intro⟩, step184857⟩, step184858⟩, True.intro⟩, True.intro⟩, step184859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184860 : Forces 13 101 12 [1,3,0,0,6,10,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step272826 : Forces 13 101 13 [1,3,11,0,6,10,0,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step272827 : Forces 13 101 13 [1,3,11,12,6,10,0,9,8,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step360021 : Forces 13 101 14 [1,3,11,0,6,10,12,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360022 : Forces 13 101 14 [1,3,11,13,6,10,12,9,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step360023 : Forces 13 101 14 [1,3,11,0,6,10,12,9,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step272828 : Forces 13 101 13 [1,3,11,0,6,10,12,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step360021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272829 : Forces 13 101 13 [1,3,11,0,6,10,0,9,8,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184861 : Forces 13 101 12 [1,3,11,0,6,10,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272827⟩, True.intro⟩, True.intro⟩, step272828⟩, True.intro⟩, True.intro⟩, step272829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184862 : Forces 13 101 12 [1,3,0,11,6,10,0,9,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step272830 : Forces 13 101 13 [1,3,0,0,6,10,11,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272831 : Forces 13 101 13 [1,3,12,0,6,10,11,9,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272832 : Forces 13 101 13 [1,3,0,12,6,10,11,9,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272833 : Forces 13 101 13 [1,3,0,0,6,10,11,9,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step184863 : Forces 13 101 12 [1,3,0,0,6,10,11,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272831⟩, step272832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272834 : Forces 13 101 13 [1,3,0,0,6,10,0,9,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step272835 : Forces 13 101 13 [1,3,12,0,6,10,0,9,8,11,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272836 : Forces 13 101 13 [1,3,0,12,6,10,0,9,8,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step272837 : Forces 13 101 13 [1,3,0,0,6,10,12,9,8,11,2,5] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step184864 : Forces 13 101 12 [1,3,0,0,6,10,0,9,8,11,2,5] [] Required := by
  refine splitGap ?_ step272834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272835⟩, step272836⟩, True.intro⟩, True.intro⟩, step272837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116137 : Forces 13 101 11 [1,3,0,0,6,10,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step184860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184861⟩, step184862⟩, True.intro⟩, True.intro⟩, step184863⟩, True.intro⟩, True.intro⟩, step184864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184865 : Forces 13 101 12 [1,3,0,0,6,0,10,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step272838 : Forces 13 101 13 [1,3,11,0,6,0,10,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272839 : Forces 13 101 13 [1,3,11,12,6,0,10,9,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360024 : Forces 13 101 14 [1,3,11,0,6,12,10,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360025 : Forces 13 101 14 [1,3,11,13,6,12,10,9,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step360026 : Forces 13 101 14 [1,3,11,0,6,12,10,9,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step272840 : Forces 13 101 13 [1,3,11,0,6,12,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step360024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272841 : Forces 13 101 13 [1,3,11,0,6,0,10,9,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184866 : Forces 13 101 12 [1,3,11,0,6,0,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272839⟩, True.intro⟩, step272840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184867 : Forces 13 101 12 [1,3,0,11,6,0,10,9,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step184868 : Forces 13 101 12 [1,3,0,0,6,11,10,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step184869 : Forces 13 101 12 [1,3,0,0,6,0,10,9,8,11,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116138 : Forces 13 101 11 [1,3,0,0,6,0,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step184865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184866⟩, step184867⟩, True.intro⟩, step184868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116139 : Forces 13 101 11 [1,3,0,0,6,0,0,9,8,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62801 : Forces 13 101 10 [1,3,0,0,6,0,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step116134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116135⟩, step116136⟩, True.intro⟩, step116137⟩, step116138⟩, True.intro⟩, True.intro⟩, step116139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62802 : Forces 13 101 10 [1,3,0,0,6,0,0,0,8,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step62803 : Forces 13 101 10 [1,3,0,0,6,0,0,0,0,8,2,5] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step62804 : Forces 13 101 10 [1,3,9,0,6,0,0,0,0,8,2,5] [] Required := by
  refine priced 1 [(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step62805 : Forces 13 101 10 [1,3,0,9,6,0,0,0,0,8,2,5] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step62806 : Forces 13 101 10 [1,3,0,0,6,9,0,0,0,8,2,5] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step184870 : Forces 13 101 12 [1,3,0,0,6,0,9,0,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step184871 : Forces 13 101 12 [1,3,11,0,6,0,9,0,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step272842 : Forces 13 101 13 [1,3,0,11,6,0,9,0,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272843 : Forces 13 101 13 [1,3,12,11,6,0,9,0,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step272844 : Forces 13 101 13 [1,3,0,11,6,12,9,0,0,8,2,5] [] Required := by
  refine priced 3 [(1,p 0xba2420e1c318818c2)] ?_
  decide +kernel

theorem step360027 : Forces 13 101 14 [1,3,0,11,6,0,9,12,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360028 : Forces 13 101 14 [1,3,13,11,6,0,9,12,0,8,2,5] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step409520 : Forces 13 101 15 [1,3,0,11,6,13,9,12,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409521 : Forces 13 101 15 [1,3,14,11,6,13,9,12,0,8,2,5] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step409522 : Forces 13 101 15 [1,3,0,11,6,13,9,12,14,8,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step360029 : Forces 13 101 14 [1,3,0,11,6,13,9,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step409520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360030 : Forces 13 101 14 [1,3,0,11,6,0,9,12,13,8,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step272845 : Forces 13 101 13 [1,3,0,11,6,0,9,12,0,8,2,5] [] Required := by
  refine splitGap ?_ step360027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360028⟩, True.intro⟩, True.intro⟩, step360029⟩, True.intro⟩, True.intro⟩, step360030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272846 : Forces 13 101 13 [1,3,0,11,6,0,9,0,12,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184872 : Forces 13 101 12 [1,3,0,11,6,0,9,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step272842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272843⟩, True.intro⟩, True.intro⟩, step272844⟩, True.intro⟩, step272845⟩, step272846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184873 : Forces 13 101 12 [1,3,0,0,6,11,9,0,0,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x2e890838b1c318818c2)] ?_
  decide +kernel

theorem step272847 : Forces 13 101 13 [1,3,0,0,6,0,9,11,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step272848 : Forces 13 101 13 [1,3,12,0,6,0,9,11,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360031 : Forces 13 101 14 [1,3,0,12,6,0,9,11,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360032 : Forces 13 101 14 [1,3,13,12,6,0,9,11,0,8,2,5] [] Required := by
  refine priced 2 [(1,p 0x25291a318a)] ?_
  decide +kernel

theorem step409523 : Forces 13 101 15 [1,3,0,12,6,13,9,11,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409524 : Forces 13 101 15 [1,3,14,12,6,13,9,11,0,8,2,5] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step409525 : Forces 13 101 15 [1,3,0,12,6,13,9,11,14,8,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step360033 : Forces 13 101 14 [1,3,0,12,6,13,9,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step409523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360034 : Forces 13 101 14 [1,3,0,12,6,0,9,11,13,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step272849 : Forces 13 101 13 [1,3,0,12,6,0,9,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step360031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360032⟩, True.intro⟩, True.intro⟩, step360033⟩, True.intro⟩, True.intro⟩, step360034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272850 : Forces 13 101 13 [1,3,0,0,6,12,9,11,0,8,2,5] [] Required := by
  refine priced 9 [(2,p 0xb92940b1c318818c2),(1,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step272851 : Forces 13 101 13 [1,3,0,0,6,0,9,11,12,8,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step184874 : Forces 13 101 12 [1,3,0,0,6,0,9,11,0,8,2,5] [] Required := by
  refine splitGap ?_ step272847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272848⟩, step272849⟩, True.intro⟩, step272850⟩, True.intro⟩, True.intro⟩, step272851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184875 : Forces 13 101 12 [1,3,0,0,6,0,9,0,11,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step116140 : Forces 13 101 11 [1,3,0,0,6,0,9,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step184870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184871⟩, step184872⟩, True.intro⟩, step184873⟩, True.intro⟩, step184874⟩, step184875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62807 : Forces 13 101 10 [1,3,0,0,6,0,9,0,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116140
  decide +kernel

theorem step184876 : Forces 13 101 12 [1,3,0,0,6,0,0,9,0,8,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step184877 : Forces 13 101 12 [1,3,11,0,6,0,0,9,0,8,2,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step272852 : Forces 13 101 13 [1,3,0,11,6,0,0,9,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step272853 : Forces 13 101 13 [1,3,12,11,6,0,0,9,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360035 : Forces 13 101 14 [1,3,0,11,6,12,0,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360036 : Forces 13 101 14 [1,3,13,11,6,12,0,9,0,8,2,5] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step409526 : Forces 13 101 15 [1,3,0,11,6,12,13,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409527 : Forces 13 101 15 [1,3,14,11,6,12,13,9,0,8,2,5] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step409528 : Forces 13 101 15 [1,3,0,11,6,12,13,9,14,8,2,5] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step360037 : Forces 13 101 14 [1,3,0,11,6,12,13,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360038 : Forces 13 101 14 [1,3,0,11,6,12,0,9,13,8,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c839839ca2c518828c2)] ?_
  decide +kernel

theorem step272854 : Forces 13 101 13 [1,3,0,11,6,12,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360037⟩, True.intro⟩, step360038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360039 : Forces 13 101 14 [1,3,0,11,6,0,12,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360040 : Forces 13 101 14 [1,3,13,11,6,0,12,9,0,8,2,5] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step409529 : Forces 13 101 15 [1,3,0,11,6,13,12,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409530 : Forces 13 101 15 [1,3,14,11,6,13,12,9,0,8,2,5] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step409531 : Forces 13 101 15 [1,3,0,11,6,13,12,9,14,8,2,5] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step360041 : Forces 13 101 14 [1,3,0,11,6,13,12,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360042 : Forces 13 101 14 [1,3,0,11,6,0,12,9,13,8,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step272855 : Forces 13 101 13 [1,3,0,11,6,0,12,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360040⟩, True.intro⟩, True.intro⟩, step360041⟩, True.intro⟩, True.intro⟩, step360042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272856 : Forces 13 101 13 [1,3,0,11,6,0,0,9,12,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step184878 : Forces 13 101 12 [1,3,0,11,6,0,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step272852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272853⟩, True.intro⟩, True.intro⟩, step272854⟩, step272855⟩, True.intro⟩, step272856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272857 : Forces 13 101 13 [1,3,0,0,6,11,0,9,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step272858 : Forces 13 101 13 [1,3,12,0,6,11,0,9,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360043 : Forces 13 101 14 [1,3,0,12,6,11,0,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360044 : Forces 13 101 14 [1,3,13,12,6,11,0,9,0,8,2,5] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step409532 : Forces 13 101 15 [1,3,0,12,6,11,13,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409533 : Forces 13 101 15 [1,3,14,12,6,11,13,9,0,8,2,5] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step409534 : Forces 13 101 15 [1,3,0,12,6,11,13,9,14,8,2,5] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step360045 : Forces 13 101 14 [1,3,0,12,6,11,13,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360046 : Forces 13 101 14 [1,3,0,12,6,11,0,9,13,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step272859 : Forces 13 101 13 [1,3,0,12,6,11,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360045⟩, True.intro⟩, step360046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272860 : Forces 13 101 13 [1,3,0,0,6,11,12,9,0,8,2,5] [] Required := by
  refine priced 9 [(2,p 0xb92940b1c318818c2),(1,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step272861 : Forces 13 101 13 [1,3,0,0,6,11,0,9,12,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step184879 : Forces 13 101 12 [1,3,0,0,6,11,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step272857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272858⟩, step272859⟩, True.intro⟩, True.intro⟩, step272860⟩, True.intro⟩, step272861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272862 : Forces 13 101 13 [1,3,0,0,6,0,11,9,0,8,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step272863 : Forces 13 101 13 [1,3,12,0,6,0,11,9,0,8,2,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step360047 : Forces 13 101 14 [1,3,0,12,6,0,11,9,0,8,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360048 : Forces 13 101 14 [1,3,13,12,6,0,11,9,0,8,2,5] [] Required := by
  refine priced 2 [(1,p 0x25291a318a)] ?_
  decide +kernel

theorem step409535 : Forces 13 101 15 [1,3,0,12,6,13,11,9,0,8,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409536 : Forces 13 101 15 [1,3,14,12,6,13,11,9,0,8,2,5] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step409537 : Forces 13 101 15 [1,3,0,12,6,13,11,9,14,8,2,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step360049 : Forces 13 101 14 [1,3,0,12,6,13,11,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step409535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360050 : Forces 13 101 14 [1,3,0,12,6,0,11,9,13,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step272864 : Forces 13 101 13 [1,3,0,12,6,0,11,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step360047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360048⟩, True.intro⟩, True.intro⟩, step360049⟩, True.intro⟩, True.intro⟩, step360050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272865 : Forces 13 101 13 [1,3,0,0,6,12,11,9,0,8,2,5] [] Required := by
  refine priced 9 [(2,p 0xb92940b1c318818c2),(1,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step272866 : Forces 13 101 13 [1,3,0,0,6,0,11,9,12,8,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step184880 : Forces 13 101 12 [1,3,0,0,6,0,11,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step272862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272863⟩, step272864⟩, True.intro⟩, step272865⟩, True.intro⟩, True.intro⟩, step272866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184881 : Forces 13 101 12 [1,3,0,0,6,0,0,9,11,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step116141 : Forces 13 101 11 [1,3,0,0,6,0,0,9,0,8,2,5] [] Required := by
  refine splitGap ?_ step184876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184877⟩, step184878⟩, True.intro⟩, step184879⟩, step184880⟩, True.intro⟩, step184881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62808 : Forces 13 101 10 [1,3,0,0,6,0,0,9,0,8,2,5] [] Required := by
  refine advance 9 11 ?_ step116141
  decide +kernel

theorem step62809 : Forces 13 101 10 [1,3,0,0,6,0,0,0,9,8,2,5] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step29507 : Forces 13 101 9 [1,3,0,0,6,0,0,0,0,8,2,5] [] Required := by
  refine splitGap ?_ step62803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62804⟩, step62805⟩, True.intro⟩, step62806⟩, step62807⟩, step62808⟩, step62809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29508 : Forces 13 101 9 [1,3,0,0,0,6,0,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29509 : Forces 13 101 9 [1,3,8,0,0,6,0,0,0,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x6574d120e61a58841842082102),(1111,p 0x5d34cf1ce61a2108),(1111,p 0x174d11ce71a2108),(2223,p 0x4d11ce7162108)] ?_
  decide +kernel

end Pure13L101
