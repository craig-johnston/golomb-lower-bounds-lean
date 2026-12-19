import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62592 : Forces 13 101 10 [1,3,0,0,5,0,0,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62593 : Forces 13 101 10 [1,3,9,0,5,0,0,7,0,0,2,6] [] Required := by
  refine priced 11 [(1,p 0x32c96941344831468a41852082902),(1,p 0x3299294113c63142908),(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step62594 : Forces 13 101 10 [1,3,0,9,5,0,0,7,0,0,2,6] [] Required := by
  refine priced 10005 [(152,p 0x32c9894174c8314418834618830c2),(454,p 0x32c9894134c831439882c518828c2),(455,p 0x32c96941344831439882c518828c2),(303,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step115336 : Forces 13 101 11 [1,3,0,0,5,9,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115337 : Forces 13 101 11 [1,3,10,0,5,9,0,7,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step115338 : Forces 13 101 11 [1,3,0,10,5,9,0,7,0,0,2,6] [] Required := by
  refine priced 10000 [(370,p 0x1964c4a0b92730939441c834618830c2),(556,p 0x1964b4a0990730839439c834518828c2),(741,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step183113 : Forces 13 101 12 [1,3,0,0,5,9,10,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183114 : Forces 13 101 12 [1,3,11,0,5,9,10,7,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step183115 : Forces 13 101 12 [1,3,0,11,5,9,10,7,0,0,2,6] [] Required := by
  refine priced 10003 [(741,p 0x65931281693894984a4a34618830c2),(370,p 0x324a521c318818c2)] ?_
  decide +kernel

theorem step270874 : Forces 13 101 13 [1,3,0,0,5,9,10,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270875 : Forces 13 101 13 [1,3,12,0,5,9,10,7,11,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb5282908)] ?_
  decide +kernel

theorem step270876 : Forces 13 101 13 [1,3,0,12,5,9,10,7,11,0,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step270877 : Forces 13 101 13 [1,3,0,0,5,9,10,7,11,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183116 : Forces 13 101 12 [1,3,0,0,5,9,10,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step270874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270875⟩, step270876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183117 : Forces 13 101 12 [1,3,0,0,5,9,10,7,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115339 : Forces 13 101 11 [1,3,0,0,5,9,10,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183114⟩, step183115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183116⟩, step183117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183118 : Forces 13 101 12 [1,3,0,0,5,9,0,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183119 : Forces 13 101 12 [1,3,11,0,5,9,0,7,10,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step183120 : Forces 13 101 12 [1,3,0,11,5,9,0,7,10,0,2,6] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step270878 : Forces 13 101 13 [1,3,0,0,5,9,11,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359236 : Forces 13 101 14 [1,3,12,0,5,9,11,7,10,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359237 : Forces 13 101 14 [1,3,12,13,5,9,11,7,10,0,2,6] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step359238 : Forces 13 101 14 [1,3,12,0,5,9,11,7,10,13,2,6] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step270879 : Forces 13 101 13 [1,3,12,0,5,9,11,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step359236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270880 : Forces 13 101 13 [1,3,0,12,5,9,11,7,10,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270881 : Forces 13 101 13 [1,3,0,0,5,9,11,7,10,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183121 : Forces 13 101 12 [1,3,0,0,5,9,11,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step270878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270879⟩, step270880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183122 : Forces 13 101 12 [1,3,0,0,5,9,0,7,10,11,2,6] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step115340 : Forces 13 101 11 [1,3,0,0,5,9,0,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183119⟩, step183120⟩, True.intro⟩, True.intro⟩, step183121⟩, True.intro⟩, True.intro⟩, step183122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183123 : Forces 13 101 12 [1,3,0,0,5,9,0,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step183124 : Forces 13 101 12 [1,3,11,0,5,9,0,7,0,10,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step359239 : Forces 13 101 14 [1,3,0,11,5,9,0,7,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359240 : Forces 13 101 14 [1,3,13,11,5,9,0,7,0,10,2,6] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step434439 : Forces 13 101 16 [1,3,0,11,5,9,13,7,0,10,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434440 : Forces 13 101 16 [1,3,15,11,5,9,13,7,0,10,2,6] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434441 : Forces 13 101 16 [1,3,0,11,5,9,13,7,15,10,2,6] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step409254 : Forces 13 101 15 [1,3,0,11,5,9,13,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step434439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359241 : Forces 13 101 14 [1,3,0,11,5,9,13,7,0,10,2,6] [] Required := by
  refine advance 4 6 ?_ step409254
  decide +kernel

theorem step359242 : Forces 13 101 14 [1,3,0,11,5,9,0,7,13,10,2,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step270882 : Forces 13 101 13 [1,3,0,11,5,9,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step359239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359241⟩, True.intro⟩, step359242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183125 : Forces 13 101 12 [1,3,0,11,5,9,0,7,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step270882
  decide +kernel

theorem step183126 : Forces 13 101 12 [1,3,0,0,5,9,11,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step183127 : Forces 13 101 12 [1,3,0,0,5,9,0,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115341 : Forces 13 101 11 [1,3,0,0,5,9,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step183123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183124⟩, step183125⟩, True.intro⟩, True.intro⟩, step183126⟩, True.intro⟩, step183127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62595 : Forces 13 101 10 [1,3,0,0,5,9,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115337⟩, step115338⟩, True.intro⟩, True.intro⟩, step115339⟩, True.intro⟩, step115340⟩, step115341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115342 : Forces 13 101 11 [1,3,0,0,5,0,9,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step183128 : Forces 13 101 12 [1,3,10,0,5,0,9,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step183129 : Forces 13 101 12 [1,3,10,11,5,0,9,7,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step183130 : Forces 13 101 12 [1,3,10,0,5,11,9,7,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step270883 : Forces 13 101 13 [1,3,10,0,5,0,9,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270884 : Forces 13 101 13 [1,3,10,12,5,0,9,7,11,0,2,6] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step270885 : Forces 13 101 13 [1,3,10,0,5,12,9,7,11,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb5282908)] ?_
  decide +kernel

theorem step270886 : Forces 13 101 13 [1,3,10,0,5,0,9,7,11,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step183131 : Forces 13 101 12 [1,3,10,0,5,0,9,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step270883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270884⟩, True.intro⟩, step270885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183132 : Forces 13 101 12 [1,3,10,0,5,0,9,7,0,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115343 : Forces 13 101 11 [1,3,10,0,5,0,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183129⟩, True.intro⟩, step183130⟩, True.intro⟩, True.intro⟩, step183131⟩, step183132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115344 : Forces 13 101 11 [1,3,0,10,5,0,9,7,0,0,2,6] [] Required := by
  refine priced 10000 [(278,p 0x1964c4a05a4e4c831441882c518828c2),(833,p 0x1964b4a04a4e44831439882c518828c2),(278,p 0xa528318c)] ?_
  decide +kernel

theorem step183133 : Forces 13 101 12 [1,3,0,0,5,10,9,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183134 : Forces 13 101 12 [1,3,11,0,5,10,9,7,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step183135 : Forces 13 101 12 [1,3,0,11,5,10,9,7,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270887 : Forces 13 101 13 [1,3,0,0,5,10,9,7,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270888 : Forces 13 101 13 [1,3,12,0,5,10,9,7,11,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270889 : Forces 13 101 13 [1,3,0,12,5,10,9,7,11,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270890 : Forces 13 101 13 [1,3,0,0,5,10,9,7,11,12,2,6] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step183136 : Forces 13 101 12 [1,3,0,0,5,10,9,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step270887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270888⟩, step270889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183137 : Forces 13 101 12 [1,3,0,0,5,10,9,7,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115345 : Forces 13 101 11 [1,3,0,0,5,10,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183134⟩, step183135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183136⟩, step183137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183138 : Forces 13 101 12 [1,3,0,0,5,0,9,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step270891 : Forces 13 101 13 [1,3,11,0,5,0,9,7,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270892 : Forces 13 101 13 [1,3,11,12,5,0,9,7,10,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270893 : Forces 13 101 13 [1,3,11,0,5,12,9,7,10,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step270894 : Forces 13 101 13 [1,3,11,0,5,0,9,7,10,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183139 : Forces 13 101 12 [1,3,11,0,5,0,9,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step270891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270892⟩, True.intro⟩, step270893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183140 : Forces 13 101 12 [1,3,0,11,5,0,9,7,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step183141 : Forces 13 101 12 [1,3,0,0,5,11,9,7,10,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183142 : Forces 13 101 12 [1,3,0,0,5,0,9,7,10,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step115346 : Forces 13 101 11 [1,3,0,0,5,0,9,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183139⟩, step183140⟩, True.intro⟩, step183141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183143 : Forces 13 101 12 [1,3,0,0,5,0,9,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step183144 : Forces 13 101 12 [1,3,11,0,5,0,9,7,0,10,2,6] [] Required := by
  refine priced 4 [(1,p 0x264a503c63142908),(1,p 0x99294063182908)] ?_
  decide +kernel

theorem step183145 : Forces 13 101 12 [1,3,0,11,5,0,9,7,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step183146 : Forces 13 101 12 [1,3,0,0,5,11,9,7,0,10,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183147 : Forces 13 101 12 [1,3,0,0,5,0,9,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115347 : Forces 13 101 11 [1,3,0,0,5,0,9,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step183143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183144⟩, step183145⟩, True.intro⟩, step183146⟩, True.intro⟩, True.intro⟩, step183147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62596 : Forces 13 101 10 [1,3,0,0,5,0,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115343⟩, step115344⟩, True.intro⟩, step115345⟩, True.intro⟩, True.intro⟩, step115346⟩, step115347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115348 : Forces 13 101 11 [1,3,0,0,5,0,0,7,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step115349 : Forces 13 101 11 [1,3,10,0,5,0,0,7,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step115350 : Forces 13 101 11 [1,3,0,10,5,0,0,7,9,0,2,6] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c9314398834518828c2),(172,p 0x19314918a4134c731431882c518828c2)] ?_
  decide +kernel

theorem step183148 : Forces 13 101 12 [1,3,0,0,5,10,0,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183149 : Forces 13 101 12 [1,3,11,0,5,10,0,7,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step183150 : Forces 13 101 12 [1,3,0,11,5,10,0,7,9,0,2,6] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step270895 : Forces 13 101 13 [1,3,0,0,5,10,11,7,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270896 : Forces 13 101 13 [1,3,12,0,5,10,11,7,9,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step270897 : Forces 13 101 13 [1,3,0,12,5,10,11,7,9,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270898 : Forces 13 101 13 [1,3,0,0,5,10,11,7,9,12,2,6] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step183151 : Forces 13 101 12 [1,3,0,0,5,10,11,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step270895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270896⟩, step270897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183152 : Forces 13 101 12 [1,3,0,0,5,10,0,7,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115351 : Forces 13 101 11 [1,3,0,0,5,10,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step183148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183149⟩, step183150⟩, True.intro⟩, True.intro⟩, step183151⟩, True.intro⟩, True.intro⟩, step183152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183153 : Forces 13 101 12 [1,3,0,0,5,0,10,7,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step270899 : Forces 13 101 13 [1,3,11,0,5,0,10,7,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270900 : Forces 13 101 13 [1,3,11,12,5,0,10,7,9,0,2,6] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step270901 : Forces 13 101 13 [1,3,11,0,5,12,10,7,9,0,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step270902 : Forces 13 101 13 [1,3,11,0,5,0,10,7,9,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183154 : Forces 13 101 12 [1,3,11,0,5,0,10,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step270899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270900⟩, True.intro⟩, step270901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183155 : Forces 13 101 12 [1,3,0,11,5,0,10,7,9,0,2,6] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step183156 : Forces 13 101 12 [1,3,0,0,5,11,10,7,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183157 : Forces 13 101 12 [1,3,0,0,5,0,10,7,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step115352 : Forces 13 101 11 [1,3,0,0,5,0,10,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step183153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183154⟩, step183155⟩, True.intro⟩, step183156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115353 : Forces 13 101 11 [1,3,0,0,5,0,0,7,9,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62597 : Forces 13 101 10 [1,3,0,0,5,0,0,7,9,0,2,6] [] Required := by
  refine splitGap ?_ step115348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115349⟩, step115350⟩, True.intro⟩, step115351⟩, step115352⟩, True.intro⟩, True.intro⟩, step115353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115354 : Forces 13 101 11 [1,3,0,0,5,0,0,7,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step115355 : Forces 13 101 11 [1,3,10,0,5,0,0,7,0,9,2,6] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step115356 : Forces 13 101 11 [1,3,0,10,5,0,0,7,0,9,2,6] [] Required := by
  refine priced 10000 [(556,p 0xc9894134c831439882c518828c2),(555,p 0xc96941344831439882c518828c2),(556,p 0x1e318c)] ?_
  decide +kernel

theorem step270903 : Forces 13 101 13 [1,3,0,0,5,10,0,7,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step270904 : Forces 13 101 13 [1,3,12,0,5,10,0,7,0,9,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step270905 : Forces 13 101 13 [1,3,0,12,5,10,0,7,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step359243 : Forces 13 101 14 [1,3,0,0,5,10,12,7,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step359244 : Forces 13 101 14 [1,3,13,0,5,10,12,7,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409255 : Forces 13 101 15 [1,3,0,13,5,10,12,7,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409256 : Forces 13 101 15 [1,3,14,13,5,10,12,7,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445316 : Forces 13 101 17 [1,3,0,13,5,10,12,7,14,9,2,6] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445317 : Forces 13 101 17 [1,3,16,13,5,10,12,7,14,9,2,6] [] Required := by
  refine collision 0 5 7 12 38 ?_
  decide +kernel

theorem step434442 : Forces 13 101 16 [1,3,0,13,5,10,12,7,14,9,2,6] [] Required := by
  refine splitGap ?_ step445316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409257 : Forces 13 101 15 [1,3,0,13,5,10,12,7,14,9,2,6] [] Required := by
  refine advance 4 6 ?_ step434442
  decide +kernel

theorem step359245 : Forces 13 101 14 [1,3,0,13,5,10,12,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step409255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359246 : Forces 13 101 14 [1,3,0,0,5,10,12,7,13,9,2,6] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step270906 : Forces 13 101 13 [1,3,0,0,5,10,12,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step359243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359244⟩, step359245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270907 : Forces 13 101 13 [1,3,0,0,5,10,0,7,12,9,2,6] [] Required := by
  refine priced 9999 [(833,p 0x1324e610728f2c518828c2),(834,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step183158 : Forces 13 101 12 [1,3,0,0,5,10,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step270903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270904⟩, step270905⟩, True.intro⟩, True.intro⟩, step270906⟩, True.intro⟩, step270907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115357 : Forces 13 101 11 [1,3,0,0,5,10,0,7,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183158
  decide +kernel

theorem step115358 : Forces 13 101 11 [1,3,0,0,5,0,10,7,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step115359 : Forces 13 101 11 [1,3,0,0,5,0,0,7,10,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62598 : Forces 13 101 10 [1,3,0,0,5,0,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step115354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115355⟩, step115356⟩, True.intro⟩, step115357⟩, step115358⟩, True.intro⟩, step115359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29417 : Forces 13 101 9 [1,3,0,0,5,0,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step62592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62593⟩, step62594⟩, True.intro⟩, step62595⟩, step62596⟩, True.intro⟩, step62597⟩, step62598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13505 : Forces 13 101 8 [1,3,0,0,5,0,0,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29417
  decide +kernel

end Pure13L101
