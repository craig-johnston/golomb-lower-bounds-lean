import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step61464 : Forces 13 101 10 [1,5,8,0,0,0,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step61465 : Forces 13 101 10 [1,5,8,9,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0xc98a4934cf3452902946),(3333,p 0x2279a294a)] ?_
  decide +kernel

theorem step114180 : Forces 13 101 11 [1,5,8,0,9,0,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step114181 : Forces 13 101 11 [1,5,8,10,9,0,0,0,2,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step182195 : Forces 13 101 12 [1,5,8,0,9,10,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182196 : Forces 13 101 12 [1,5,8,11,9,10,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269903 : Forces 13 101 13 [1,5,8,0,9,10,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269904 : Forces 13 101 13 [1,5,8,12,9,10,11,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step269905 : Forces 13 101 13 [1,5,8,0,9,10,11,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269906 : Forces 13 101 13 [1,5,8,0,9,10,11,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182197 : Forces 13 101 12 [1,5,8,0,9,10,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269905⟩, True.intro⟩, step269906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182198 : Forces 13 101 12 [1,5,8,0,9,10,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182199 : Forces 13 101 12 [1,5,8,0,9,10,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114182 : Forces 13 101 11 [1,5,8,0,9,10,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182196⟩, True.intro⟩, True.intro⟩, step182197⟩, step182198⟩, True.intro⟩, step182199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182200 : Forces 13 101 12 [1,5,8,0,9,0,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182201 : Forces 13 101 12 [1,5,8,11,9,0,10,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269907 : Forces 13 101 13 [1,5,8,0,9,11,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269908 : Forces 13 101 13 [1,5,8,12,9,11,10,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step269909 : Forces 13 101 13 [1,5,8,0,9,11,10,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269910 : Forces 13 101 13 [1,5,8,0,9,11,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step182202 : Forces 13 101 12 [1,5,8,0,9,11,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269909⟩, True.intro⟩, step269910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182203 : Forces 13 101 12 [1,5,8,0,9,0,10,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182204 : Forces 13 101 12 [1,5,8,0,9,0,10,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114183 : Forces 13 101 11 [1,5,8,0,9,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182201⟩, True.intro⟩, step182202⟩, True.intro⟩, step182203⟩, True.intro⟩, step182204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114184 : Forces 13 101 11 [1,5,8,0,9,0,0,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step114185 : Forces 13 101 11 [1,5,8,0,9,0,0,0,2,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step61466 : Forces 13 101 10 [1,5,8,0,9,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114181⟩, True.intro⟩, step114182⟩, step114183⟩, step114184⟩, True.intro⟩, step114185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114186 : Forces 13 101 11 [1,5,8,0,0,9,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step182205 : Forces 13 101 12 [1,5,8,10,0,9,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step182206 : Forces 13 101 12 [1,5,8,10,11,9,0,0,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269911 : Forces 13 101 13 [1,5,8,10,0,9,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269912 : Forces 13 101 13 [1,5,8,10,12,9,11,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step269913 : Forces 13 101 13 [1,5,8,10,0,9,11,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269914 : Forces 13 101 13 [1,5,8,10,0,9,11,0,2,12,4,3] [] Required := by
  refine collision 2 4 8 11 18 ?_
  decide +kernel

theorem step182207 : Forces 13 101 12 [1,5,8,10,0,9,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269912⟩, True.intro⟩, True.intro⟩, step269913⟩, True.intro⟩, step269914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182208 : Forces 13 101 12 [1,5,8,10,0,9,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182209 : Forces 13 101 12 [1,5,8,10,0,9,0,0,2,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step114187 : Forces 13 101 11 [1,5,8,10,0,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182206⟩, True.intro⟩, step182207⟩, step182208⟩, True.intro⟩, step182209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182210 : Forces 13 101 12 [1,5,8,0,10,9,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182211 : Forces 13 101 12 [1,5,8,11,10,9,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269915 : Forces 13 101 13 [1,5,8,0,10,9,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269916 : Forces 13 101 13 [1,5,8,12,10,9,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269917 : Forces 13 101 13 [1,5,8,0,10,9,11,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269918 : Forces 13 101 13 [1,5,8,0,10,9,11,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182212 : Forces 13 101 12 [1,5,8,0,10,9,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269917⟩, True.intro⟩, step269918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182213 : Forces 13 101 12 [1,5,8,0,10,9,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182214 : Forces 13 101 12 [1,5,8,0,10,9,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114188 : Forces 13 101 11 [1,5,8,0,10,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182211⟩, True.intro⟩, True.intro⟩, step182212⟩, step182213⟩, True.intro⟩, step182214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182215 : Forces 13 101 12 [1,5,8,0,0,9,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182216 : Forces 13 101 12 [1,5,8,11,0,9,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step269919 : Forces 13 101 13 [1,5,8,0,11,9,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269920 : Forces 13 101 13 [1,5,8,12,11,9,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step269921 : Forces 13 101 13 [1,5,8,0,11,9,10,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269922 : Forces 13 101 13 [1,5,8,0,11,9,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182217 : Forces 13 101 12 [1,5,8,0,11,9,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269921⟩, True.intro⟩, step269922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182218 : Forces 13 101 12 [1,5,8,0,0,9,10,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182219 : Forces 13 101 12 [1,5,8,0,0,9,10,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114189 : Forces 13 101 11 [1,5,8,0,0,9,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182216⟩, step182217⟩, True.intro⟩, True.intro⟩, step182218⟩, True.intro⟩, step182219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114190 : Forces 13 101 11 [1,5,8,0,0,9,0,10,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e68a41842082102),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step114191 : Forces 13 101 11 [1,5,8,0,0,9,0,0,2,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step61467 : Forces 13 101 10 [1,5,8,0,0,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114187⟩, step114188⟩, True.intro⟩, step114189⟩, step114190⟩, True.intro⟩, step114191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114192 : Forces 13 101 11 [1,5,8,0,0,0,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step114193 : Forces 13 101 11 [1,5,8,10,0,0,9,0,2,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c524992838f3452902946),(3333,p 0x21081a294a)] ?_
  decide +kernel

theorem step182220 : Forces 13 101 12 [1,5,8,0,10,0,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182221 : Forces 13 101 12 [1,5,8,11,10,0,9,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269923 : Forces 13 101 13 [1,5,8,0,10,11,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269924 : Forces 13 101 13 [1,5,8,12,10,11,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269925 : Forces 13 101 13 [1,5,8,0,10,11,9,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269926 : Forces 13 101 13 [1,5,8,0,10,11,9,0,2,12,4,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step182222 : Forces 13 101 12 [1,5,8,0,10,11,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269925⟩, True.intro⟩, step269926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182223 : Forces 13 101 12 [1,5,8,0,10,0,9,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182224 : Forces 13 101 12 [1,5,8,0,10,0,9,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114194 : Forces 13 101 11 [1,5,8,0,10,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182221⟩, True.intro⟩, step182222⟩, True.intro⟩, step182223⟩, True.intro⟩, step182224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182225 : Forces 13 101 12 [1,5,8,0,0,10,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182226 : Forces 13 101 12 [1,5,8,11,0,10,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step269927 : Forces 13 101 13 [1,5,8,0,11,10,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434189 : Forces 13 101 16 [1,5,8,12,11,10,9,0,2,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434190 : Forces 13 101 16 [1,5,8,12,11,10,9,15,2,0,4,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step434191 : Forces 13 101 16 [1,5,8,12,11,10,9,0,2,15,4,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step408849 : Forces 13 101 15 [1,5,8,12,11,10,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step434189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434190⟩, True.intro⟩, step434191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358711 : Forces 13 101 14 [1,5,8,12,11,10,9,0,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step408849
  decide +kernel

theorem step269928 : Forces 13 101 13 [1,5,8,12,11,10,9,0,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step358711
  decide +kernel

theorem step269929 : Forces 13 101 13 [1,5,8,0,11,10,9,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269930 : Forces 13 101 13 [1,5,8,0,11,10,9,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182227 : Forces 13 101 12 [1,5,8,0,11,10,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269929⟩, True.intro⟩, step269930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182228 : Forces 13 101 12 [1,5,8,0,0,10,9,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182229 : Forces 13 101 12 [1,5,8,0,0,10,9,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114195 : Forces 13 101 11 [1,5,8,0,0,10,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182226⟩, step182227⟩, True.intro⟩, True.intro⟩, step182228⟩, True.intro⟩, step182229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114196 : Forces 13 101 11 [1,5,8,0,0,0,9,10,2,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e6962106),(5000,p 0x6962108)] ?_
  decide +kernel

theorem step114197 : Forces 13 101 11 [1,5,8,0,0,0,9,0,2,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step61468 : Forces 13 101 10 [1,5,8,0,0,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114193⟩, step114194⟩, step114195⟩, True.intro⟩, step114196⟩, True.intro⟩, step114197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61469 : Forces 13 101 10 [1,5,8,0,0,0,0,9,2,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699e68a41852082902),(370,p 0x32629231482699e58a41842082102),(1111,p 0x1e6962108),(1111,p 0x79a294a)] ?_
  decide +kernel

theorem step61470 : Forces 13 101 10 [1,5,8,0,0,0,0,0,2,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step28854 : Forces 13 101 9 [1,5,8,0,0,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61465⟩, step61466⟩, step61467⟩, step61468⟩, step61469⟩, True.intro⟩, step61470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61471 : Forces 13 101 10 [1,5,0,8,0,0,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step61472 : Forces 13 101 10 [1,5,9,8,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262925d34cf18a40a51852882942),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step114198 : Forces 13 101 11 [1,5,0,8,9,0,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step114199 : Forces 13 101 11 [1,5,10,8,9,0,0,0,2,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step182230 : Forces 13 101 12 [1,5,0,8,9,10,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182231 : Forces 13 101 12 [1,5,11,8,9,10,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269931 : Forces 13 101 13 [1,5,0,8,9,10,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269932 : Forces 13 101 13 [1,5,12,8,9,10,11,0,2,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step358712 : Forces 13 101 14 [1,5,0,8,9,10,11,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358713 : Forces 13 101 14 [1,5,13,8,9,10,11,12,2,0,4,3] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step358714 : Forces 13 101 14 [1,5,0,8,9,10,11,12,2,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step269933 : Forces 13 101 13 [1,5,0,8,9,10,11,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269934 : Forces 13 101 13 [1,5,0,8,9,10,11,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182232 : Forces 13 101 12 [1,5,0,8,9,10,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269933⟩, True.intro⟩, step269934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269935 : Forces 13 101 13 [1,5,0,8,9,10,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step269936 : Forces 13 101 13 [1,5,12,8,9,10,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step408850 : Forces 13 101 15 [1,5,0,8,9,10,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408851 : Forces 13 101 15 [1,5,14,8,9,10,12,11,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step408852 : Forces 13 101 15 [1,5,0,8,9,10,12,11,2,14,4,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step358715 : Forces 13 101 14 [1,5,0,8,9,10,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269937 : Forces 13 101 13 [1,5,0,8,9,10,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358715
  decide +kernel

theorem step269938 : Forces 13 101 13 [1,5,0,8,9,10,0,11,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182233 : Forces 13 101 12 [1,5,0,8,9,10,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269937⟩, True.intro⟩, True.intro⟩, step269938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182234 : Forces 13 101 12 [1,5,0,8,9,10,0,0,2,11,4,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step114200 : Forces 13 101 11 [1,5,0,8,9,10,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182232⟩, step182233⟩, True.intro⟩, step182234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182235 : Forces 13 101 12 [1,5,0,8,9,0,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182236 : Forces 13 101 12 [1,5,11,8,9,0,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step269939 : Forces 13 101 13 [1,5,0,8,9,11,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269940 : Forces 13 101 13 [1,5,12,8,9,11,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step358716 : Forces 13 101 14 [1,5,0,8,9,11,10,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358717 : Forces 13 101 14 [1,5,13,8,9,11,10,12,2,0,4,3] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step358718 : Forces 13 101 14 [1,5,0,8,9,11,10,12,2,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step269941 : Forces 13 101 13 [1,5,0,8,9,11,10,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269942 : Forces 13 101 13 [1,5,0,8,9,11,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step182237 : Forces 13 101 12 [1,5,0,8,9,11,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269941⟩, True.intro⟩, step269942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269943 : Forces 13 101 13 [1,5,0,8,9,0,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step269944 : Forces 13 101 13 [1,5,12,8,9,0,10,11,2,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step269945 : Forces 13 101 13 [1,5,0,8,9,12,10,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step269946 : Forces 13 101 13 [1,5,0,8,9,0,10,11,2,12,4,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step182238 : Forces 13 101 12 [1,5,0,8,9,0,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269944⟩, True.intro⟩, True.intro⟩, step269945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182239 : Forces 13 101 12 [1,5,0,8,9,0,10,0,2,11,4,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step114201 : Forces 13 101 11 [1,5,0,8,9,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182236⟩, True.intro⟩, True.intro⟩, step182237⟩, True.intro⟩, step182238⟩, True.intro⟩, step182239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182240 : Forces 13 101 12 [1,5,0,8,9,0,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step182241 : Forces 13 101 12 [1,5,11,8,9,0,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step358719 : Forces 13 101 14 [1,5,0,8,9,11,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358720 : Forces 13 101 14 [1,5,13,8,9,11,0,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step408853 : Forces 13 101 15 [1,5,0,8,9,11,13,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408854 : Forces 13 101 15 [1,5,14,8,9,11,13,10,2,0,4,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step408855 : Forces 13 101 15 [1,5,0,8,9,11,13,10,2,14,4,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step358721 : Forces 13 101 14 [1,5,0,8,9,11,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358722 : Forces 13 101 14 [1,5,0,8,9,11,0,10,2,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step269947 : Forces 13 101 13 [1,5,0,8,9,11,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358721⟩, True.intro⟩, True.intro⟩, step358722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182242 : Forces 13 101 12 [1,5,0,8,9,11,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step269947
  decide +kernel

theorem step358723 : Forces 13 101 14 [1,5,0,8,9,0,11,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step358724 : Forces 13 101 14 [1,5,13,8,9,0,11,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step408856 : Forces 13 101 15 [1,5,0,8,9,13,11,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408857 : Forces 13 101 15 [1,5,14,8,9,13,11,10,2,0,4,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step408858 : Forces 13 101 15 [1,5,0,8,9,13,11,10,2,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step358725 : Forces 13 101 14 [1,5,0,8,9,13,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358726 : Forces 13 101 14 [1,5,0,8,9,0,11,10,2,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step269948 : Forces 13 101 13 [1,5,0,8,9,0,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358724⟩, True.intro⟩, True.intro⟩, step358725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182243 : Forces 13 101 12 [1,5,0,8,9,0,11,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step269948
  decide +kernel

theorem step182244 : Forces 13 101 12 [1,5,0,8,9,0,0,10,2,11,4,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step114202 : Forces 13 101 11 [1,5,0,8,9,0,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182241⟩, True.intro⟩, True.intro⟩, step182242⟩, step182243⟩, True.intro⟩, True.intro⟩, step182244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114203 : Forces 13 101 11 [1,5,0,8,9,0,0,0,2,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step61473 : Forces 13 101 10 [1,5,0,8,9,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114199⟩, True.intro⟩, True.intro⟩, step114200⟩, step114201⟩, step114202⟩, True.intro⟩, step114203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114204 : Forces 13 101 11 [1,5,0,8,0,9,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182245 : Forces 13 101 12 [1,5,10,8,0,9,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step182246 : Forces 13 101 12 [1,5,10,8,11,9,0,0,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269949 : Forces 13 101 13 [1,5,10,8,0,9,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269950 : Forces 13 101 13 [1,5,10,8,12,9,11,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step269951 : Forces 13 101 13 [1,5,10,8,0,9,11,12,2,0,4,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step269952 : Forces 13 101 13 [1,5,10,8,0,9,11,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182247 : Forces 13 101 12 [1,5,10,8,0,9,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269950⟩, True.intro⟩, True.intro⟩, step269951⟩, True.intro⟩, step269952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269953 : Forces 13 101 13 [1,5,10,8,0,9,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step269954 : Forces 13 101 13 [1,5,10,8,12,9,0,11,2,0,4,3] [] Required := by
  refine priced 9999 [(312,p 0xc98a48c520a92730939439c8),(313,p 0x64c5245a904c939839ca),(625,p 0x64c52452904c939839ca)] ?_
  decide +kernel

theorem step269955 : Forces 13 101 13 [1,5,10,8,0,9,12,11,2,0,4,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step269956 : Forces 13 101 13 [1,5,10,8,0,9,0,11,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182248 : Forces 13 101 12 [1,5,10,8,0,9,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269954⟩, True.intro⟩, step269955⟩, True.intro⟩, True.intro⟩, step269956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182249 : Forces 13 101 12 [1,5,10,8,0,9,0,0,2,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step114205 : Forces 13 101 11 [1,5,10,8,0,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182246⟩, True.intro⟩, step182247⟩, step182248⟩, True.intro⟩, step182249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182250 : Forces 13 101 12 [1,5,0,8,10,9,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182251 : Forces 13 101 12 [1,5,11,8,10,9,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269957 : Forces 13 101 13 [1,5,0,8,10,9,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269958 : Forces 13 101 13 [1,5,12,8,10,9,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step358727 : Forces 13 101 14 [1,5,0,8,10,9,11,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358728 : Forces 13 101 14 [1,5,13,8,10,9,11,12,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step358729 : Forces 13 101 14 [1,5,0,8,10,9,11,12,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step269959 : Forces 13 101 13 [1,5,0,8,10,9,11,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269960 : Forces 13 101 13 [1,5,0,8,10,9,11,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182252 : Forces 13 101 12 [1,5,0,8,10,9,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269959⟩, True.intro⟩, step269960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269961 : Forces 13 101 13 [1,5,0,8,10,9,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step269962 : Forces 13 101 13 [1,5,12,8,10,9,0,11,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step408859 : Forces 13 101 15 [1,5,0,8,10,9,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408860 : Forces 13 101 15 [1,5,14,8,10,9,12,11,2,0,4,3] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step408861 : Forces 13 101 15 [1,5,0,8,10,9,12,11,2,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358730 : Forces 13 101 14 [1,5,0,8,10,9,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269963 : Forces 13 101 13 [1,5,0,8,10,9,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358730
  decide +kernel

theorem step269964 : Forces 13 101 13 [1,5,0,8,10,9,0,11,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182253 : Forces 13 101 12 [1,5,0,8,10,9,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269963⟩, True.intro⟩, True.intro⟩, step269964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182254 : Forces 13 101 12 [1,5,0,8,10,9,0,0,2,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step114206 : Forces 13 101 11 [1,5,0,8,10,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182252⟩, step182253⟩, True.intro⟩, step182254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182255 : Forces 13 101 12 [1,5,0,8,0,9,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182256 : Forces 13 101 12 [1,5,11,8,0,9,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step182257 : Forces 13 101 12 [1,5,0,8,11,9,10,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269965 : Forces 13 101 13 [1,5,0,8,0,9,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408862 : Forces 13 101 15 [1,5,12,8,0,9,10,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step408863 : Forces 13 101 15 [1,5,12,8,14,9,10,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step408864 : Forces 13 101 15 [1,5,12,8,0,9,10,11,2,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step358731 : Forces 13 101 14 [1,5,12,8,0,9,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269966 : Forces 13 101 13 [1,5,12,8,0,9,10,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358731
  decide +kernel

theorem step269967 : Forces 13 101 13 [1,5,0,8,12,9,10,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step269968 : Forces 13 101 13 [1,5,0,8,0,9,10,11,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182258 : Forces 13 101 12 [1,5,0,8,0,9,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269966⟩, True.intro⟩, step269967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182259 : Forces 13 101 12 [1,5,0,8,0,9,10,0,2,11,4,3] [] Required := by
  refine priced 25 [(1,p 0x32520e25061e39482c418820c2),(3,p 0x1525071e314824418820c2)] ?_
  decide +kernel

theorem step114207 : Forces 13 101 11 [1,5,0,8,0,9,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182256⟩, True.intro⟩, step182257⟩, True.intro⟩, True.intro⟩, step182258⟩, True.intro⟩, step182259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182260 : Forces 13 101 12 [1,5,0,8,0,9,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182261 : Forces 13 101 12 [1,5,11,8,0,9,0,10,2,0,4,3] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520992730f18a40a51852882942),(588,p 0x3262922d482649cc3c62902946),(1765,p 0x739c294a)] ?_
  decide +kernel

theorem step358732 : Forces 13 101 14 [1,5,0,8,11,9,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358733 : Forces 13 101 14 [1,5,13,8,11,9,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step408865 : Forces 13 101 15 [1,5,0,8,11,9,13,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408866 : Forces 13 101 15 [1,5,14,8,11,9,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step408867 : Forces 13 101 15 [1,5,0,8,11,9,13,10,2,14,4,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step358734 : Forces 13 101 14 [1,5,0,8,11,9,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358735 : Forces 13 101 14 [1,5,0,8,11,9,0,10,2,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step269969 : Forces 13 101 13 [1,5,0,8,11,9,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358734⟩, True.intro⟩, True.intro⟩, step358735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182262 : Forces 13 101 12 [1,5,0,8,11,9,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step269969
  decide +kernel

theorem step358736 : Forces 13 101 14 [1,5,0,8,0,9,11,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358737 : Forces 13 101 14 [1,5,13,8,0,9,11,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step358738 : Forces 13 101 14 [1,5,0,8,13,9,11,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358739 : Forces 13 101 14 [1,5,0,8,0,9,11,10,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step269970 : Forces 13 101 13 [1,5,0,8,0,9,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358737⟩, True.intro⟩, step358738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182263 : Forces 13 101 12 [1,5,0,8,0,9,11,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step269970
  decide +kernel

theorem step182264 : Forces 13 101 12 [1,5,0,8,0,9,0,10,2,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114208 : Forces 13 101 11 [1,5,0,8,0,9,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182261⟩, True.intro⟩, step182262⟩, True.intro⟩, step182263⟩, True.intro⟩, True.intro⟩, step182264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114209 : Forces 13 101 11 [1,5,0,8,0,9,0,0,2,10,4,3] [] Required := by
  refine priced 10000 [(238,p 0x65524e61e394824418820c2),(952,p 0x5531ce61e314824418820c2),(715,p 0x5511ce61a314824318818c2),(952,p 0x739c294a)] ?_
  decide +kernel

theorem step61474 : Forces 13 101 10 [1,5,0,8,0,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114205⟩, True.intro⟩, step114206⟩, True.intro⟩, step114207⟩, step114208⟩, True.intro⟩, step114209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114210 : Forces 13 101 11 [1,5,0,8,0,0,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step182265 : Forces 13 101 12 [1,5,10,8,0,0,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step182266 : Forces 13 101 12 [1,5,10,8,11,0,9,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269971 : Forces 13 101 13 [1,5,10,8,0,11,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269972 : Forces 13 101 13 [1,5,10,8,12,11,9,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step269973 : Forces 13 101 13 [1,5,10,8,0,11,9,12,2,0,4,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step269974 : Forces 13 101 13 [1,5,10,8,0,11,9,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182267 : Forces 13 101 12 [1,5,10,8,0,11,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269972⟩, True.intro⟩, True.intro⟩, step269973⟩, True.intro⟩, step269974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269975 : Forces 13 101 13 [1,5,10,8,0,0,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step269976 : Forces 13 101 13 [1,5,10,8,12,0,9,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step408868 : Forces 13 101 15 [1,5,10,8,0,12,9,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step408869 : Forces 13 101 15 [1,5,10,8,14,12,9,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step408870 : Forces 13 101 15 [1,5,10,8,0,12,9,11,2,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358740 : Forces 13 101 14 [1,5,10,8,0,12,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269977 : Forces 13 101 13 [1,5,10,8,0,12,9,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358740
  decide +kernel

theorem step269978 : Forces 13 101 13 [1,5,10,8,0,0,9,11,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182268 : Forces 13 101 12 [1,5,10,8,0,0,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269976⟩, step269977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182269 : Forces 13 101 12 [1,5,10,8,0,0,9,0,2,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step114211 : Forces 13 101 11 [1,5,10,8,0,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182266⟩, step182267⟩, True.intro⟩, step182268⟩, True.intro⟩, step182269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182270 : Forces 13 101 12 [1,5,0,8,10,0,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182271 : Forces 13 101 12 [1,5,11,8,10,0,9,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269979 : Forces 13 101 13 [1,5,0,8,10,11,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269980 : Forces 13 101 13 [1,5,12,8,10,11,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269981 : Forces 13 101 13 [1,5,0,8,10,11,9,12,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step269982 : Forces 13 101 13 [1,5,0,8,10,11,9,0,2,12,4,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step182272 : Forces 13 101 12 [1,5,0,8,10,11,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269981⟩, True.intro⟩, step269982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269983 : Forces 13 101 13 [1,5,0,8,10,0,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step269984 : Forces 13 101 13 [1,5,12,8,10,0,9,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step269985 : Forces 13 101 13 [1,5,0,8,10,12,9,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step269986 : Forces 13 101 13 [1,5,0,8,10,0,9,11,2,12,4,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step182273 : Forces 13 101 12 [1,5,0,8,10,0,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269984⟩, True.intro⟩, True.intro⟩, step269985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182274 : Forces 13 101 12 [1,5,0,8,10,0,9,0,2,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step114212 : Forces 13 101 11 [1,5,0,8,10,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182271⟩, True.intro⟩, True.intro⟩, step182272⟩, True.intro⟩, step182273⟩, True.intro⟩, step182274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182275 : Forces 13 101 12 [1,5,0,8,0,10,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182276 : Forces 13 101 12 [1,5,11,8,0,10,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step182277 : Forces 13 101 12 [1,5,0,8,11,10,9,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269987 : Forces 13 101 13 [1,5,0,8,0,10,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269988 : Forces 13 101 13 [1,5,12,8,0,10,9,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step269989 : Forces 13 101 13 [1,5,0,8,12,10,9,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step269990 : Forces 13 101 13 [1,5,0,8,0,10,9,11,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182278 : Forces 13 101 12 [1,5,0,8,0,10,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269988⟩, True.intro⟩, step269989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182279 : Forces 13 101 12 [1,5,0,8,0,10,9,0,2,11,4,3] [] Required := by
  refine priced 25 [(1,p 0x32520e25061e39482c418820c2),(3,p 0x1525071e314824418820c2)] ?_
  decide +kernel

theorem step114213 : Forces 13 101 11 [1,5,0,8,0,10,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182276⟩, True.intro⟩, step182277⟩, True.intro⟩, True.intro⟩, step182278⟩, True.intro⟩, step182279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182280 : Forces 13 101 12 [1,5,0,8,0,0,9,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step182281 : Forces 13 101 12 [1,5,11,8,0,0,9,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step182282 : Forces 13 101 12 [1,5,0,8,11,0,9,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step358741 : Forces 13 101 14 [1,5,0,8,0,11,9,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358742 : Forces 13 101 14 [1,5,13,8,0,11,9,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step358743 : Forces 13 101 14 [1,5,0,8,13,11,9,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step358744 : Forces 13 101 14 [1,5,0,8,0,11,9,10,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step269991 : Forces 13 101 13 [1,5,0,8,0,11,9,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358742⟩, True.intro⟩, step358743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182283 : Forces 13 101 12 [1,5,0,8,0,11,9,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step269991
  decide +kernel

theorem step182284 : Forces 13 101 12 [1,5,0,8,0,0,9,10,2,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step114214 : Forces 13 101 11 [1,5,0,8,0,0,9,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182281⟩, True.intro⟩, step182282⟩, step182283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114215 : Forces 13 101 11 [1,5,0,8,0,0,9,0,2,10,4,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61475 : Forces 13 101 10 [1,5,0,8,0,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114211⟩, True.intro⟩, step114212⟩, step114213⟩, True.intro⟩, step114214⟩, True.intro⟩, step114215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61476 : Forces 13 101 10 [1,5,0,8,0,0,0,9,2,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0x32629231482699e31482c518828c2),(555,p 0x32629231482699e31482c418820c2),(1111,p 0xf34529418c6),(1111,p 0x79a294a)] ?_
  decide +kernel

theorem step61477 : Forces 13 101 10 [1,5,0,8,0,0,0,0,2,9,4,3] [] Required := by
  refine priced 3 [(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step28855 : Forces 13 101 9 [1,5,0,8,0,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61472⟩, True.intro⟩, step61473⟩, step61474⟩, step61475⟩, step61476⟩, True.intro⟩, step61477⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
