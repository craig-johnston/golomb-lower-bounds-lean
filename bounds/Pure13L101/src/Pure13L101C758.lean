import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66722 : Forces 13 101 10 [1,6,0,8,0,0,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step122120 : Forces 13 101 11 [1,6,9,8,0,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step122121 : Forces 13 101 11 [1,6,9,8,10,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step195028 : Forces 13 101 12 [1,6,9,8,0,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195029 : Forces 13 101 12 [1,6,9,8,11,10,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step283877 : Forces 13 101 13 [1,6,9,8,0,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step366101 : Forces 13 101 14 [1,6,9,8,12,10,11,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366102 : Forces 13 101 14 [1,6,9,8,12,10,11,13,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step366103 : Forces 13 101 14 [1,6,9,8,12,10,11,0,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step283878 : Forces 13 101 13 [1,6,9,8,12,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366102⟩, True.intro⟩, step366103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283879 : Forces 13 101 13 [1,6,9,8,0,10,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step283880 : Forces 13 101 13 [1,6,9,8,0,10,11,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195030 : Forces 13 101 12 [1,6,9,8,0,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283878⟩, True.intro⟩, True.intro⟩, step283879⟩, True.intro⟩, step283880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195031 : Forces 13 101 12 [1,6,9,8,0,10,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195032 : Forces 13 101 12 [1,6,9,8,0,10,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122122 : Forces 13 101 11 [1,6,9,8,0,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195029⟩, True.intro⟩, step195030⟩, step195031⟩, True.intro⟩, step195032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195033 : Forces 13 101 12 [1,6,9,8,0,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step283881 : Forces 13 101 13 [1,6,9,8,11,0,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step283882 : Forces 13 101 13 [1,6,9,8,11,12,10,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step283883 : Forces 13 101 13 [1,6,9,8,11,0,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step283884 : Forces 13 101 13 [1,6,9,8,11,0,10,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195034 : Forces 13 101 12 [1,6,9,8,11,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283882⟩, True.intro⟩, step283883⟩, True.intro⟩, step283884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283885 : Forces 13 101 13 [1,6,9,8,0,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step283886 : Forces 13 101 13 [1,6,9,8,12,11,10,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step283887 : Forces 13 101 13 [1,6,9,8,0,11,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step283888 : Forces 13 101 13 [1,6,9,8,0,11,10,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195035 : Forces 13 101 12 [1,6,9,8,0,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283886⟩, True.intro⟩, True.intro⟩, step283887⟩, True.intro⟩, step283888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195036 : Forces 13 101 12 [1,6,9,8,0,0,10,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195037 : Forces 13 101 12 [1,6,9,8,0,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122123 : Forces 13 101 11 [1,6,9,8,0,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195034⟩, step195035⟩, True.intro⟩, step195036⟩, True.intro⟩, step195037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195038 : Forces 13 101 12 [1,6,9,8,0,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step195039 : Forces 13 101 12 [1,6,9,8,11,0,0,10,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step283889 : Forces 13 101 13 [1,6,9,8,0,11,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283890 : Forces 13 101 13 [1,6,9,8,12,11,0,10,4,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step283891 : Forces 13 101 13 [1,6,9,8,0,11,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step283892 : Forces 13 101 13 [1,6,9,8,0,11,0,10,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195040 : Forces 13 101 12 [1,6,9,8,0,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283890⟩, True.intro⟩, step283891⟩, True.intro⟩, True.intro⟩, step283892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283893 : Forces 13 101 13 [1,6,9,8,0,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step366104 : Forces 13 101 14 [1,6,9,8,12,0,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366105 : Forces 13 101 14 [1,6,9,8,12,13,11,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step366106 : Forces 13 101 14 [1,6,9,8,12,0,11,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step283894 : Forces 13 101 13 [1,6,9,8,12,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283895 : Forces 13 101 13 [1,6,9,8,0,12,11,10,4,0,2,3] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step283896 : Forces 13 101 13 [1,6,9,8,0,0,11,10,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195041 : Forces 13 101 12 [1,6,9,8,0,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283894⟩, step283895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195042 : Forces 13 101 12 [1,6,9,8,0,0,0,10,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122124 : Forces 13 101 11 [1,6,9,8,0,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195039⟩, step195040⟩, step195041⟩, True.intro⟩, True.intro⟩, step195042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122125 : Forces 13 101 11 [1,6,9,8,0,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66723 : Forces 13 101 10 [1,6,9,8,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122121⟩, step122122⟩, step122123⟩, step122124⟩, True.intro⟩, step122125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122126 : Forces 13 101 11 [1,6,0,8,9,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step122127 : Forces 13 101 11 [1,6,10,8,9,0,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step195043 : Forces 13 101 12 [1,6,0,8,9,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195044 : Forces 13 101 12 [1,6,11,8,9,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step283897 : Forces 13 101 13 [1,6,0,8,9,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step283898 : Forces 13 101 13 [1,6,12,8,9,10,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step283899 : Forces 13 101 13 [1,6,0,8,9,10,11,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step283900 : Forces 13 101 13 [1,6,0,8,9,10,11,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195045 : Forces 13 101 12 [1,6,0,8,9,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283899⟩, True.intro⟩, step283900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283901 : Forces 13 101 13 [1,6,0,8,9,10,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283902 : Forces 13 101 13 [1,6,12,8,9,10,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step283903 : Forces 13 101 13 [1,6,0,8,9,10,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step283904 : Forces 13 101 13 [1,6,0,8,9,10,0,11,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195046 : Forces 13 101 12 [1,6,0,8,9,10,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step283901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283903⟩, True.intro⟩, True.intro⟩, step283904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195047 : Forces 13 101 12 [1,6,0,8,9,10,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122128 : Forces 13 101 11 [1,6,0,8,9,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195045⟩, step195046⟩, True.intro⟩, step195047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195048 : Forces 13 101 12 [1,6,0,8,9,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195049 : Forces 13 101 12 [1,6,11,8,9,0,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step283905 : Forces 13 101 13 [1,6,0,8,9,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step283906 : Forces 13 101 13 [1,6,12,8,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step366107 : Forces 13 101 14 [1,6,0,8,9,11,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366108 : Forces 13 101 14 [1,6,13,8,9,11,10,12,4,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step366109 : Forces 13 101 14 [1,6,0,8,9,11,10,12,4,13,2,3] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step283907 : Forces 13 101 13 [1,6,0,8,9,11,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283908 : Forces 13 101 13 [1,6,0,8,9,11,10,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195050 : Forces 13 101 12 [1,6,0,8,9,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283907⟩, True.intro⟩, step283908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283909 : Forces 13 101 13 [1,6,0,8,9,0,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366110 : Forces 13 101 14 [1,6,12,8,9,0,10,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412735 : Forces 13 101 15 [1,6,12,8,9,13,10,11,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step412736 : Forces 13 101 15 [1,6,12,8,9,13,10,11,4,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step366111 : Forces 13 101 14 [1,6,12,8,9,13,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step412735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366112 : Forces 13 101 14 [1,6,12,8,9,0,10,11,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283910 : Forces 13 101 13 [1,6,12,8,9,0,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283911 : Forces 13 101 13 [1,6,0,8,9,12,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283912 : Forces 13 101 13 [1,6,0,8,9,0,10,11,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195051 : Forces 13 101 12 [1,6,0,8,9,0,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step283909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283910⟩, True.intro⟩, True.intro⟩, step283911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195052 : Forces 13 101 12 [1,6,0,8,9,0,10,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122129 : Forces 13 101 11 [1,6,0,8,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195049⟩, True.intro⟩, True.intro⟩, step195050⟩, True.intro⟩, step195051⟩, True.intro⟩, step195052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195053 : Forces 13 101 12 [1,6,0,8,9,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195054 : Forces 13 101 12 [1,6,11,8,9,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step283913 : Forces 13 101 13 [1,6,0,8,9,11,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283914 : Forces 13 101 13 [1,6,12,8,9,11,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step366113 : Forces 13 101 14 [1,6,0,8,9,11,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366114 : Forces 13 101 14 [1,6,13,8,9,11,12,10,4,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step366115 : Forces 13 101 14 [1,6,0,8,9,11,12,10,4,13,2,3] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step283915 : Forces 13 101 13 [1,6,0,8,9,11,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283916 : Forces 13 101 13 [1,6,0,8,9,11,0,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195055 : Forces 13 101 12 [1,6,0,8,9,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283915⟩, True.intro⟩, True.intro⟩, step283916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283917 : Forces 13 101 13 [1,6,0,8,9,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366116 : Forces 13 101 14 [1,6,12,8,9,0,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436094 : Forces 13 101 16 [1,6,12,8,9,13,11,10,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step436095 : Forces 13 101 16 [1,6,12,8,9,13,11,10,4,15,2,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step412737 : Forces 13 101 15 [1,6,12,8,9,13,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step436094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366117 : Forces 13 101 14 [1,6,12,8,9,13,11,10,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412737
  decide +kernel

theorem step366118 : Forces 13 101 14 [1,6,12,8,9,0,11,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283918 : Forces 13 101 13 [1,6,12,8,9,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283919 : Forces 13 101 13 [1,6,0,8,9,12,11,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283920 : Forces 13 101 13 [1,6,0,8,9,0,11,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195056 : Forces 13 101 12 [1,6,0,8,9,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283918⟩, True.intro⟩, True.intro⟩, step283919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195057 : Forces 13 101 12 [1,6,0,8,9,0,0,10,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122130 : Forces 13 101 11 [1,6,0,8,9,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195054⟩, True.intro⟩, True.intro⟩, step195055⟩, step195056⟩, True.intro⟩, True.intro⟩, step195057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122131 : Forces 13 101 11 [1,6,0,8,9,0,0,0,4,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x65344731439882c518828c2),(1,p 0x44f34631418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step66724 : Forces 13 101 10 [1,6,0,8,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122127⟩, True.intro⟩, True.intro⟩, step122128⟩, step122129⟩, step122130⟩, True.intro⟩, step122131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122132 : Forces 13 101 11 [1,6,0,8,0,9,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step195058 : Forces 13 101 12 [1,6,10,8,0,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step283921 : Forces 13 101 13 [1,6,10,8,11,9,0,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step366119 : Forces 13 101 14 [1,6,10,8,11,9,12,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366120 : Forces 13 101 14 [1,6,10,8,11,9,12,13,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step366121 : Forces 13 101 14 [1,6,10,8,11,9,12,0,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283922 : Forces 13 101 13 [1,6,10,8,11,9,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366120⟩, True.intro⟩, step366121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283923 : Forces 13 101 13 [1,6,10,8,11,9,0,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step283924 : Forces 13 101 13 [1,6,10,8,11,9,0,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195059 : Forces 13 101 12 [1,6,10,8,11,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283922⟩, step283923⟩, True.intro⟩, step283924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283925 : Forces 13 101 13 [1,6,10,8,0,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step283926 : Forces 13 101 13 [1,6,10,8,12,9,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step283927 : Forces 13 101 13 [1,6,10,8,0,9,11,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step283928 : Forces 13 101 13 [1,6,10,8,0,9,11,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195060 : Forces 13 101 12 [1,6,10,8,0,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283926⟩, True.intro⟩, True.intro⟩, step283927⟩, True.intro⟩, step283928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283929 : Forces 13 101 13 [1,6,10,8,0,9,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step366122 : Forces 13 101 14 [1,6,10,8,12,9,0,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366123 : Forces 13 101 14 [1,6,10,8,12,9,13,11,4,0,2,3] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step366124 : Forces 13 101 14 [1,6,10,8,12,9,0,11,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283930 : Forces 13 101 13 [1,6,10,8,12,9,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366123⟩, True.intro⟩, True.intro⟩, step366124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366125 : Forces 13 101 14 [1,6,10,8,0,9,12,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step366126 : Forces 13 101 14 [1,6,10,8,13,9,12,11,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step366127 : Forces 13 101 14 [1,6,10,8,0,9,12,11,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283931 : Forces 13 101 13 [1,6,10,8,0,9,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283932 : Forces 13 101 13 [1,6,10,8,0,9,0,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195061 : Forces 13 101 12 [1,6,10,8,0,9,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step283929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283930⟩, True.intro⟩, step283931⟩, True.intro⟩, True.intro⟩, step283932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195062 : Forces 13 101 12 [1,6,10,8,0,9,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122133 : Forces 13 101 11 [1,6,10,8,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195059⟩, True.intro⟩, step195060⟩, step195061⟩, True.intro⟩, step195062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195063 : Forces 13 101 12 [1,6,0,8,10,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195064 : Forces 13 101 12 [1,6,11,8,10,9,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step283933 : Forces 13 101 13 [1,6,0,8,10,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step283934 : Forces 13 101 13 [1,6,12,8,10,9,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step283935 : Forces 13 101 13 [1,6,0,8,10,9,11,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step283936 : Forces 13 101 13 [1,6,0,8,10,9,11,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195065 : Forces 13 101 12 [1,6,0,8,10,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283935⟩, True.intro⟩, step283936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283937 : Forces 13 101 13 [1,6,0,8,10,9,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283938 : Forces 13 101 13 [1,6,12,8,10,9,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step283939 : Forces 13 101 13 [1,6,0,8,10,9,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step283940 : Forces 13 101 13 [1,6,0,8,10,9,0,11,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195066 : Forces 13 101 12 [1,6,0,8,10,9,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step283937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283939⟩, True.intro⟩, True.intro⟩, step283940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195067 : Forces 13 101 12 [1,6,0,8,10,9,0,0,4,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1544739839ca24318818c2)] ?_
  decide +kernel

theorem step122134 : Forces 13 101 11 [1,6,0,8,10,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195065⟩, step195066⟩, True.intro⟩, step195067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195068 : Forces 13 101 12 [1,6,0,8,0,9,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195069 : Forces 13 101 12 [1,6,11,8,0,9,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step195070 : Forces 13 101 12 [1,6,0,8,11,9,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step283941 : Forces 13 101 13 [1,6,0,8,0,9,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283942 : Forces 13 101 13 [1,6,12,8,0,9,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283943 : Forces 13 101 13 [1,6,0,8,12,9,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283944 : Forces 13 101 13 [1,6,0,8,0,9,10,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step195071 : Forces 13 101 12 [1,6,0,8,0,9,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step283941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283942⟩, True.intro⟩, step283943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195072 : Forces 13 101 12 [1,6,0,8,0,9,10,0,4,11,2,3] [] Required := by
  refine priced 9999 [(278,p 0x324a0e25061e394824418820c2),(833,p 0x2a4a0e21061e314824418820c2),(833,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step122135 : Forces 13 101 11 [1,6,0,8,0,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195069⟩, True.intro⟩, step195070⟩, True.intro⟩, True.intro⟩, step195071⟩, True.intro⟩, step195072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195073 : Forces 13 101 12 [1,6,0,8,0,9,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283945 : Forces 13 101 13 [1,6,11,8,0,9,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step366128 : Forces 13 101 14 [1,6,11,8,12,9,0,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step436096 : Forces 13 101 16 [1,6,11,8,12,9,13,10,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step436097 : Forces 13 101 16 [1,6,11,8,12,9,13,10,4,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step412738 : Forces 13 101 15 [1,6,11,8,12,9,13,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step436096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366129 : Forces 13 101 14 [1,6,11,8,12,9,13,10,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412738
  decide +kernel

theorem step366130 : Forces 13 101 14 [1,6,11,8,12,9,0,10,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step283946 : Forces 13 101 13 [1,6,11,8,12,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366129⟩, True.intro⟩, True.intro⟩, step366130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283947 : Forces 13 101 13 [1,6,11,8,0,9,12,10,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step283948 : Forces 13 101 13 [1,6,11,8,0,9,0,10,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195074 : Forces 13 101 12 [1,6,11,8,0,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283946⟩, True.intro⟩, step283947⟩, True.intro⟩, True.intro⟩, step283948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283949 : Forces 13 101 13 [1,6,0,8,11,9,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283950 : Forces 13 101 13 [1,6,12,8,11,9,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step366131 : Forces 13 101 14 [1,6,0,8,11,9,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366132 : Forces 13 101 14 [1,6,13,8,11,9,12,10,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step366133 : Forces 13 101 14 [1,6,0,8,11,9,12,10,4,13,2,3] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step283951 : Forces 13 101 13 [1,6,0,8,11,9,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283952 : Forces 13 101 13 [1,6,0,8,11,9,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195075 : Forces 13 101 12 [1,6,0,8,11,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283951⟩, True.intro⟩, True.intro⟩, step283952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283953 : Forces 13 101 13 [1,6,0,8,0,9,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283954 : Forces 13 101 13 [1,6,12,8,0,9,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step283955 : Forces 13 101 13 [1,6,0,8,12,9,11,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283956 : Forces 13 101 13 [1,6,0,8,0,9,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195076 : Forces 13 101 12 [1,6,0,8,0,9,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283954⟩, True.intro⟩, step283955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195077 : Forces 13 101 12 [1,6,0,8,0,9,0,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122136 : Forces 13 101 11 [1,6,0,8,0,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195074⟩, True.intro⟩, step195075⟩, True.intro⟩, step195076⟩, True.intro⟩, True.intro⟩, step195077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122137 : Forces 13 101 11 [1,6,0,8,0,9,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step66725 : Forces 13 101 10 [1,6,0,8,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122133⟩, True.intro⟩, step122134⟩, True.intro⟩, step122135⟩, step122136⟩, True.intro⟩, step122137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122138 : Forces 13 101 11 [1,6,0,8,0,0,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step195078 : Forces 13 101 12 [1,6,10,8,0,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step283957 : Forces 13 101 13 [1,6,10,8,11,0,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366134 : Forces 13 101 14 [1,6,10,8,11,12,9,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366135 : Forces 13 101 14 [1,6,10,8,11,12,9,13,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step366136 : Forces 13 101 14 [1,6,10,8,11,12,9,0,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283958 : Forces 13 101 13 [1,6,10,8,11,12,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366135⟩, True.intro⟩, step366136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283959 : Forces 13 101 13 [1,6,10,8,11,0,9,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step283960 : Forces 13 101 13 [1,6,10,8,11,0,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195079 : Forces 13 101 12 [1,6,10,8,11,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283958⟩, True.intro⟩, step283959⟩, True.intro⟩, step283960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283961 : Forces 13 101 13 [1,6,10,8,0,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step283962 : Forces 13 101 13 [1,6,10,8,12,11,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step283963 : Forces 13 101 13 [1,6,10,8,0,11,9,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step283964 : Forces 13 101 13 [1,6,10,8,0,11,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195080 : Forces 13 101 12 [1,6,10,8,0,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283962⟩, True.intro⟩, True.intro⟩, step283963⟩, True.intro⟩, step283964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195081 : Forces 13 101 12 [1,6,10,8,0,0,9,11,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step195082 : Forces 13 101 12 [1,6,10,8,0,0,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122139 : Forces 13 101 11 [1,6,10,8,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195079⟩, step195080⟩, True.intro⟩, step195081⟩, True.intro⟩, step195082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195083 : Forces 13 101 12 [1,6,0,8,10,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195084 : Forces 13 101 12 [1,6,11,8,10,0,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283965 : Forces 13 101 13 [1,6,0,8,10,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step283966 : Forces 13 101 13 [1,6,12,8,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step283967 : Forces 13 101 13 [1,6,0,8,10,11,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283968 : Forces 13 101 13 [1,6,0,8,10,11,9,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195085 : Forces 13 101 12 [1,6,0,8,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283967⟩, True.intro⟩, step283968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283969 : Forces 13 101 13 [1,6,0,8,10,0,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step283970 : Forces 13 101 13 [1,6,12,8,10,0,9,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step366137 : Forces 13 101 14 [1,6,0,8,10,12,9,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366138 : Forces 13 101 14 [1,6,13,8,10,12,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step366139 : Forces 13 101 14 [1,6,0,8,10,12,9,11,4,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283971 : Forces 13 101 13 [1,6,0,8,10,12,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283972 : Forces 13 101 13 [1,6,0,8,10,0,9,11,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195086 : Forces 13 101 12 [1,6,0,8,10,0,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step283969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283970⟩, True.intro⟩, True.intro⟩, step283971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195087 : Forces 13 101 12 [1,6,0,8,10,0,9,0,4,11,2,3] [] Required := by
  refine priced 11 [(1,p 0x324a0e44731439882c418820c2),(1,p 0x26420e3c6314318824318818c2)] ?_
  decide +kernel

theorem step122140 : Forces 13 101 11 [1,6,0,8,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195084⟩, True.intro⟩, True.intro⟩, step195085⟩, True.intro⟩, step195086⟩, True.intro⟩, step195087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195088 : Forces 13 101 12 [1,6,0,8,0,10,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195089 : Forces 13 101 12 [1,6,11,8,0,10,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step195090 : Forces 13 101 12 [1,6,0,8,11,10,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step283973 : Forces 13 101 13 [1,6,0,8,0,10,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283974 : Forces 13 101 13 [1,6,12,8,0,10,9,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step283975 : Forces 13 101 13 [1,6,0,8,12,10,9,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step283976 : Forces 13 101 13 [1,6,0,8,0,10,9,11,4,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step195091 : Forces 13 101 12 [1,6,0,8,0,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step283973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283974⟩, True.intro⟩, step283975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195092 : Forces 13 101 12 [1,6,0,8,0,10,9,0,4,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e294824318818c2)] ?_
  decide +kernel

theorem step122141 : Forces 13 101 11 [1,6,0,8,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195089⟩, True.intro⟩, step195090⟩, True.intro⟩, True.intro⟩, step195091⟩, True.intro⟩, step195092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195093 : Forces 13 101 12 [1,6,0,8,0,0,9,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195094 : Forces 13 101 12 [1,6,11,8,0,0,9,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step195095 : Forces 13 101 12 [1,6,0,8,11,0,9,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step283977 : Forces 13 101 13 [1,6,0,8,0,11,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283978 : Forces 13 101 13 [1,6,12,8,0,11,9,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step283979 : Forces 13 101 13 [1,6,0,8,12,11,9,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step283980 : Forces 13 101 13 [1,6,0,8,0,11,9,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195096 : Forces 13 101 12 [1,6,0,8,0,11,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step283977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283978⟩, True.intro⟩, step283979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195097 : Forces 13 101 12 [1,6,0,8,0,0,9,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step122142 : Forces 13 101 11 [1,6,0,8,0,0,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195094⟩, True.intro⟩, step195095⟩, step195096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122143 : Forces 13 101 11 [1,6,0,8,0,0,9,0,4,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c79e314824318818c2),(1,p 0x4c941c79a294824318818c2)] ?_
  decide +kernel

theorem step66726 : Forces 13 101 10 [1,6,0,8,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122139⟩, True.intro⟩, step122140⟩, step122141⟩, True.intro⟩, step122142⟩, True.intro⟩, step122143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122144 : Forces 13 101 11 [1,6,0,8,0,0,0,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step195098 : Forces 13 101 12 [1,6,10,8,0,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step195099 : Forces 13 101 12 [1,6,10,8,11,0,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step283981 : Forces 13 101 13 [1,6,10,8,0,11,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283982 : Forces 13 101 13 [1,6,10,8,12,11,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992730839439c8),(741,p 0x64c52462904c939839ca),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step283983 : Forces 13 101 13 [1,6,10,8,0,11,12,9,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step283984 : Forces 13 101 13 [1,6,10,8,0,11,0,9,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195100 : Forces 13 101 12 [1,6,10,8,0,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283982⟩, True.intro⟩, step283983⟩, True.intro⟩, True.intro⟩, step283984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195101 : Forces 13 101 12 [1,6,10,8,0,0,11,9,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step195102 : Forces 13 101 12 [1,6,10,8,0,0,0,9,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122145 : Forces 13 101 11 [1,6,10,8,0,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195099⟩, step195100⟩, step195101⟩, True.intro⟩, True.intro⟩, step195102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195103 : Forces 13 101 12 [1,6,0,8,10,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195104 : Forces 13 101 12 [1,6,11,8,10,0,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283985 : Forces 13 101 13 [1,6,0,8,10,11,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283986 : Forces 13 101 13 [1,6,12,8,10,11,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283987 : Forces 13 101 13 [1,6,0,8,10,11,12,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283988 : Forces 13 101 13 [1,6,0,8,10,11,0,9,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195105 : Forces 13 101 12 [1,6,0,8,10,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283987⟩, True.intro⟩, True.intro⟩, step283988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283989 : Forces 13 101 13 [1,6,0,8,10,0,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step283990 : Forces 13 101 13 [1,6,12,8,10,0,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step412739 : Forces 13 101 15 [1,6,0,8,10,12,11,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412740 : Forces 13 101 15 [1,6,14,8,10,12,11,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step412741 : Forces 13 101 15 [1,6,0,8,10,12,11,9,4,14,2,3] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step366140 : Forces 13 101 14 [1,6,0,8,10,12,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283991 : Forces 13 101 13 [1,6,0,8,10,12,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366140
  decide +kernel

theorem step283992 : Forces 13 101 13 [1,6,0,8,10,0,11,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195106 : Forces 13 101 12 [1,6,0,8,10,0,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283990⟩, True.intro⟩, True.intro⟩, step283991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195107 : Forces 13 101 12 [1,6,0,8,10,0,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122146 : Forces 13 101 11 [1,6,0,8,10,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195104⟩, True.intro⟩, True.intro⟩, step195105⟩, step195106⟩, True.intro⟩, True.intro⟩, step195107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195108 : Forces 13 101 12 [1,6,0,8,0,10,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283993 : Forces 13 101 13 [1,6,11,8,0,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412742 : Forces 13 101 15 [1,6,11,8,12,10,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412743 : Forces 13 101 15 [1,6,11,8,12,10,14,9,4,0,2,3] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step412744 : Forces 13 101 15 [1,6,11,8,12,10,0,9,4,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step366141 : Forces 13 101 14 [1,6,11,8,12,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412743⟩, True.intro⟩, True.intro⟩, step412744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283994 : Forces 13 101 13 [1,6,11,8,12,10,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366141
  decide +kernel

theorem step283995 : Forces 13 101 13 [1,6,11,8,0,10,12,9,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step283996 : Forces 13 101 13 [1,6,11,8,0,10,0,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195109 : Forces 13 101 12 [1,6,11,8,0,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283994⟩, True.intro⟩, step283995⟩, True.intro⟩, True.intro⟩, step283996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283997 : Forces 13 101 13 [1,6,0,8,11,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283998 : Forces 13 101 13 [1,6,12,8,11,10,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step283999 : Forces 13 101 13 [1,6,0,8,11,10,12,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284000 : Forces 13 101 13 [1,6,0,8,11,10,0,9,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195110 : Forces 13 101 12 [1,6,0,8,11,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283999⟩, True.intro⟩, True.intro⟩, step284000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284001 : Forces 13 101 13 [1,6,0,8,0,10,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284002 : Forces 13 101 13 [1,6,12,8,0,10,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step284003 : Forces 13 101 13 [1,6,0,8,12,10,11,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step284004 : Forces 13 101 13 [1,6,0,8,0,10,11,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195111 : Forces 13 101 12 [1,6,0,8,0,10,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284002⟩, True.intro⟩, step284003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195112 : Forces 13 101 12 [1,6,0,8,0,10,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122147 : Forces 13 101 11 [1,6,0,8,0,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195109⟩, True.intro⟩, step195110⟩, True.intro⟩, step195111⟩, True.intro⟩, True.intro⟩, step195112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195113 : Forces 13 101 12 [1,6,0,8,0,0,10,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195114 : Forces 13 101 12 [1,6,11,8,0,0,10,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step195115 : Forces 13 101 12 [1,6,0,8,11,0,10,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step284005 : Forces 13 101 13 [1,6,0,8,0,11,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284006 : Forces 13 101 13 [1,6,12,8,0,11,10,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step284007 : Forces 13 101 13 [1,6,0,8,12,11,10,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step284008 : Forces 13 101 13 [1,6,0,8,0,11,10,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195116 : Forces 13 101 12 [1,6,0,8,0,11,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284006⟩, True.intro⟩, step284007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195117 : Forces 13 101 12 [1,6,0,8,0,0,10,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122148 : Forces 13 101 11 [1,6,0,8,0,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195114⟩, True.intro⟩, step195115⟩, step195116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122149 : Forces 13 101 11 [1,6,0,8,0,0,0,9,4,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step66727 : Forces 13 101 10 [1,6,0,8,0,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122145⟩, True.intro⟩, step122146⟩, step122147⟩, step122148⟩, True.intro⟩, True.intro⟩, step122149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66728 : Forces 13 101 10 [1,6,0,8,0,0,0,0,4,9,2,3] [] Required := by
  refine priced 9999 [(769,p 0xca689e31482c418820c2),(769,p 0x9a679e314824418820c2),(770,p 0x89e6962948)] ?_
  decide +kernel

theorem step31517 : Forces 13 101 9 [1,6,0,8,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66723⟩, True.intro⟩, step66724⟩, step66725⟩, step66726⟩, step66727⟩, True.intro⟩, step66728⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
