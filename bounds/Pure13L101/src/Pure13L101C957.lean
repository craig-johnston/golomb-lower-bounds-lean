import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step129868 : Forces 13 101 11 [1,3,9,0,0,7,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step204789 : Forces 13 101 12 [1,3,9,10,0,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step204790 : Forces 13 101 12 [1,3,9,10,11,7,0,0,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c839839ca),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step416195 : Forces 13 101 15 [1,3,9,10,0,7,11,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437175 : Forces 13 101 16 [1,3,9,10,14,7,11,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437176 : Forces 13 101 16 [1,3,9,10,14,7,11,15,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step437177 : Forces 13 101 16 [1,3,9,10,14,7,11,0,5,15,6,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step416196 : Forces 13 101 15 [1,3,9,10,14,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437176⟩, True.intro⟩, step437177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416197 : Forces 13 101 15 [1,3,9,10,0,7,11,14,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step416198 : Forces 13 101 15 [1,3,9,10,0,7,11,0,5,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step373243 : Forces 13 101 14 [1,3,9,10,0,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416196⟩, True.intro⟩, True.intro⟩, step416197⟩, True.intro⟩, step416198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295875 : Forces 13 101 13 [1,3,9,10,0,7,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373243
  decide +kernel

theorem step204791 : Forces 13 101 12 [1,3,9,10,0,7,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295875
  decide +kernel

theorem step416199 : Forces 13 101 15 [1,3,9,10,0,7,0,11,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step437178 : Forces 13 101 16 [1,3,9,10,14,7,0,11,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437179 : Forces 13 101 16 [1,3,9,10,14,7,15,11,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step437180 : Forces 13 101 16 [1,3,9,10,14,7,0,11,5,15,6,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step416200 : Forces 13 101 15 [1,3,9,10,14,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step437178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437179⟩, True.intro⟩, True.intro⟩, step437180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437181 : Forces 13 101 16 [1,3,9,10,0,7,14,11,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437182 : Forces 13 101 16 [1,3,9,10,15,7,14,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437183 : Forces 13 101 16 [1,3,9,10,0,7,14,11,5,15,6,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step416201 : Forces 13 101 15 [1,3,9,10,0,7,14,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step437181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416202 : Forces 13 101 15 [1,3,9,10,0,7,0,11,5,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step373244 : Forces 13 101 14 [1,3,9,10,0,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step416199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416200⟩, True.intro⟩, step416201⟩, True.intro⟩, True.intro⟩, step416202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295876 : Forces 13 101 13 [1,3,9,10,0,7,0,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373244
  decide +kernel

theorem step204792 : Forces 13 101 12 [1,3,9,10,0,7,0,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295876
  decide +kernel

theorem step204793 : Forces 13 101 12 [1,3,9,10,0,7,0,0,5,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step129869 : Forces 13 101 11 [1,3,9,10,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204790⟩, True.intro⟩, step204791⟩, step204792⟩, True.intro⟩, step204793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204794 : Forces 13 101 12 [1,3,9,0,10,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step204795 : Forces 13 101 12 [1,3,9,11,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c839839ca),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step416203 : Forces 13 101 15 [1,3,9,0,10,7,11,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437184 : Forces 13 101 16 [1,3,9,14,10,7,11,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437185 : Forces 13 101 16 [1,3,9,14,10,7,11,15,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step437186 : Forces 13 101 16 [1,3,9,14,10,7,11,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step416204 : Forces 13 101 15 [1,3,9,14,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437185⟩, True.intro⟩, step437186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437187 : Forces 13 101 16 [1,3,9,0,10,7,11,14,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437188 : Forces 13 101 16 [1,3,9,15,10,7,11,14,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437189 : Forces 13 101 16 [1,3,9,0,10,7,11,14,5,15,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step416205 : Forces 13 101 15 [1,3,9,0,10,7,11,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step437187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437190 : Forces 13 101 16 [1,3,9,0,10,7,11,0,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step437191 : Forces 13 101 16 [1,3,9,15,10,7,11,0,5,14,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437192 : Forces 13 101 16 [1,3,9,0,10,7,11,15,5,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step416206 : Forces 13 101 15 [1,3,9,0,10,7,11,0,5,14,6,2] [] Required := by
  refine splitGap ?_ step437190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373245 : Forces 13 101 14 [1,3,9,0,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416205⟩, True.intro⟩, step416206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295877 : Forces 13 101 13 [1,3,9,0,10,7,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373245
  decide +kernel

theorem step204796 : Forces 13 101 12 [1,3,9,0,10,7,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295877
  decide +kernel

theorem step204797 : Forces 13 101 12 [1,3,9,0,10,7,0,11,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step204798 : Forces 13 101 12 [1,3,9,0,10,7,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129870 : Forces 13 101 11 [1,3,9,0,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204795⟩, True.intro⟩, True.intro⟩, step204796⟩, step204797⟩, True.intro⟩, step204798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204799 : Forces 13 101 12 [1,3,9,0,0,7,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step416207 : Forces 13 101 15 [1,3,9,11,0,7,10,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437193 : Forces 13 101 16 [1,3,9,11,14,7,10,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437194 : Forces 13 101 16 [1,3,9,11,14,7,10,15,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step437195 : Forces 13 101 16 [1,3,9,11,14,7,10,0,5,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step416208 : Forces 13 101 15 [1,3,9,11,14,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437194⟩, True.intro⟩, step437195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416209 : Forces 13 101 15 [1,3,9,11,0,7,10,14,5,0,6,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step416210 : Forces 13 101 15 [1,3,9,11,0,7,10,0,5,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step373246 : Forces 13 101 14 [1,3,9,11,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416208⟩, True.intro⟩, True.intro⟩, step416209⟩, True.intro⟩, step416210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295878 : Forces 13 101 13 [1,3,9,11,0,7,10,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373246
  decide +kernel

theorem step204800 : Forces 13 101 12 [1,3,9,11,0,7,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295878
  decide +kernel

theorem step416211 : Forces 13 101 15 [1,3,9,0,11,7,10,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437196 : Forces 13 101 16 [1,3,9,14,11,7,10,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437197 : Forces 13 101 16 [1,3,9,14,11,7,10,15,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437198 : Forces 13 101 16 [1,3,9,14,11,7,10,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step416212 : Forces 13 101 15 [1,3,9,14,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437197⟩, True.intro⟩, step437198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437199 : Forces 13 101 16 [1,3,9,0,11,7,10,14,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437200 : Forces 13 101 16 [1,3,9,15,11,7,10,14,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step437201 : Forces 13 101 16 [1,3,9,0,11,7,10,14,5,15,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step416213 : Forces 13 101 15 [1,3,9,0,11,7,10,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step437199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437202 : Forces 13 101 16 [1,3,9,0,11,7,10,0,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step437203 : Forces 13 101 16 [1,3,9,15,11,7,10,0,5,14,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437204 : Forces 13 101 16 [1,3,9,0,11,7,10,15,5,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step416214 : Forces 13 101 15 [1,3,9,0,11,7,10,0,5,14,6,2] [] Required := by
  refine splitGap ?_ step437202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373247 : Forces 13 101 14 [1,3,9,0,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416213⟩, True.intro⟩, step416214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295879 : Forces 13 101 13 [1,3,9,0,11,7,10,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373247
  decide +kernel

theorem step204801 : Forces 13 101 12 [1,3,9,0,11,7,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295879
  decide +kernel

theorem step204802 : Forces 13 101 12 [1,3,9,0,0,7,10,11,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step204803 : Forces 13 101 12 [1,3,9,0,0,7,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129871 : Forces 13 101 11 [1,3,9,0,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204800⟩, step204801⟩, True.intro⟩, True.intro⟩, step204802⟩, True.intro⟩, step204803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129872 : Forces 13 101 11 [1,3,9,0,0,7,0,10,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step129873 : Forces 13 101 11 [1,3,9,0,0,7,0,0,5,10,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x5511ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step71622 : Forces 13 101 10 [1,3,9,0,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129869⟩, step129870⟩, True.intro⟩, step129871⟩, step129872⟩, True.intro⟩, step129873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129874 : Forces 13 101 11 [1,3,0,9,0,7,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204804 : Forces 13 101 12 [1,3,10,9,0,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step204805 : Forces 13 101 12 [1,3,10,9,11,7,0,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314932992730739439c8),(1,p 0x1931492a992730739439c8)] ?_
  decide +kernel

theorem step295880 : Forces 13 101 13 [1,3,10,9,0,7,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295881 : Forces 13 101 13 [1,3,10,9,12,7,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step295882 : Forces 13 101 13 [1,3,10,9,0,7,11,12,5,0,6,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step295883 : Forces 13 101 13 [1,3,10,9,0,7,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204806 : Forces 13 101 12 [1,3,10,9,0,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295881⟩, True.intro⟩, True.intro⟩, step295882⟩, True.intro⟩, step295883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295884 : Forces 13 101 13 [1,3,10,9,0,7,0,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step295885 : Forces 13 101 13 [1,3,10,9,12,7,0,11,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step295886 : Forces 13 101 13 [1,3,10,9,0,7,12,11,5,0,6,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step295887 : Forces 13 101 13 [1,3,10,9,0,7,0,11,5,12,6,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step204807 : Forces 13 101 12 [1,3,10,9,0,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295885⟩, True.intro⟩, step295886⟩, True.intro⟩, True.intro⟩, step295887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204808 : Forces 13 101 12 [1,3,10,9,0,7,0,0,5,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step129875 : Forces 13 101 11 [1,3,10,9,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204805⟩, True.intro⟩, step204806⟩, step204807⟩, True.intro⟩, step204808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204809 : Forces 13 101 12 [1,3,0,9,10,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204810 : Forces 13 101 12 [1,3,11,9,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314932992730739439c8),(1,p 0x1931492a992730739439c8)] ?_
  decide +kernel

theorem step295888 : Forces 13 101 13 [1,3,0,9,10,7,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step373248 : Forces 13 101 14 [1,3,12,9,10,7,11,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step373249 : Forces 13 101 14 [1,3,12,9,10,7,11,13,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step373250 : Forces 13 101 14 [1,3,12,9,10,7,11,0,5,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step295889 : Forces 13 101 13 [1,3,12,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step373248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373249⟩, True.intro⟩, step373250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295890 : Forces 13 101 13 [1,3,0,9,10,7,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295891 : Forces 13 101 13 [1,3,0,9,10,7,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204811 : Forces 13 101 12 [1,3,0,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295890⟩, True.intro⟩, step295891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295892 : Forces 13 101 13 [1,3,0,9,10,7,0,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295893 : Forces 13 101 13 [1,3,12,9,10,7,0,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295894 : Forces 13 101 13 [1,3,0,9,10,7,12,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step295895 : Forces 13 101 13 [1,3,0,9,10,7,0,11,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204812 : Forces 13 101 12 [1,3,0,9,10,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295894⟩, True.intro⟩, True.intro⟩, step295895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204813 : Forces 13 101 12 [1,3,0,9,10,7,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step129876 : Forces 13 101 11 [1,3,0,9,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204811⟩, step204812⟩, True.intro⟩, step204813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204814 : Forces 13 101 12 [1,3,0,9,0,7,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295896 : Forces 13 101 13 [1,3,11,9,0,7,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step373251 : Forces 13 101 14 [1,3,11,9,12,7,10,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step373252 : Forces 13 101 14 [1,3,11,9,12,7,10,13,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step373253 : Forces 13 101 14 [1,3,11,9,12,7,10,0,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step295897 : Forces 13 101 13 [1,3,11,9,12,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step373251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373252⟩, True.intro⟩, step373253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295898 : Forces 13 101 13 [1,3,11,9,0,7,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295899 : Forces 13 101 13 [1,3,11,9,0,7,10,0,5,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step204815 : Forces 13 101 12 [1,3,11,9,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295897⟩, True.intro⟩, True.intro⟩, step295898⟩, True.intro⟩, step295899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295900 : Forces 13 101 13 [1,3,0,9,11,7,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step373254 : Forces 13 101 14 [1,3,12,9,11,7,10,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step373255 : Forces 13 101 14 [1,3,12,9,11,7,10,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step373256 : Forces 13 101 14 [1,3,12,9,11,7,10,0,5,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step295901 : Forces 13 101 13 [1,3,12,9,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step373254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373255⟩, True.intro⟩, step373256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295902 : Forces 13 101 13 [1,3,0,9,11,7,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295903 : Forces 13 101 13 [1,3,0,9,11,7,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204816 : Forces 13 101 12 [1,3,0,9,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295902⟩, True.intro⟩, step295903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295904 : Forces 13 101 13 [1,3,0,9,0,7,10,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295905 : Forces 13 101 13 [1,3,12,9,0,7,10,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295906 : Forces 13 101 13 [1,3,0,9,12,7,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step295907 : Forces 13 101 13 [1,3,0,9,0,7,10,11,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step204817 : Forces 13 101 12 [1,3,0,9,0,7,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295905⟩, True.intro⟩, step295906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204818 : Forces 13 101 12 [1,3,0,9,0,7,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129877 : Forces 13 101 11 [1,3,0,9,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204815⟩, True.intro⟩, step204816⟩, True.intro⟩, True.intro⟩, step204817⟩, True.intro⟩, step204818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204819 : Forces 13 101 12 [1,3,0,9,0,7,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204820 : Forces 13 101 12 [1,3,11,9,0,7,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295908 : Forces 13 101 13 [1,3,0,9,11,7,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295909 : Forces 13 101 13 [1,3,12,9,11,7,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295910 : Forces 13 101 13 [1,3,0,9,11,7,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295911 : Forces 13 101 13 [1,3,0,9,11,7,0,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204821 : Forces 13 101 12 [1,3,0,9,11,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295910⟩, True.intro⟩, True.intro⟩, step295911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295912 : Forces 13 101 13 [1,3,0,9,0,7,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295913 : Forces 13 101 13 [1,3,12,9,0,7,11,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295914 : Forces 13 101 13 [1,3,0,9,12,7,11,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step295915 : Forces 13 101 13 [1,3,0,9,0,7,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204822 : Forces 13 101 12 [1,3,0,9,0,7,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295913⟩, True.intro⟩, step295914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204823 : Forces 13 101 12 [1,3,0,9,0,7,0,10,5,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129878 : Forces 13 101 11 [1,3,0,9,0,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204820⟩, True.intro⟩, step204821⟩, True.intro⟩, step204822⟩, True.intro⟩, True.intro⟩, step204823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204824 : Forces 13 101 12 [1,3,0,9,0,7,0,0,5,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204825 : Forces 13 101 12 [1,3,11,9,0,7,0,0,5,10,6,2] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step204826 : Forces 13 101 12 [1,3,0,9,11,7,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step204827 : Forces 13 101 12 [1,3,0,9,0,7,11,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step204828 : Forces 13 101 12 [1,3,0,9,0,7,0,11,5,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step129879 : Forces 13 101 11 [1,3,0,9,0,7,0,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step204824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204825⟩, True.intro⟩, step204826⟩, True.intro⟩, step204827⟩, step204828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71623 : Forces 13 101 10 [1,3,0,9,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129875⟩, True.intro⟩, step129876⟩, True.intro⟩, step129877⟩, step129878⟩, True.intro⟩, step129879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129880 : Forces 13 101 11 [1,3,0,0,9,7,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step204829 : Forces 13 101 12 [1,3,10,0,9,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step295916 : Forces 13 101 13 [1,3,10,11,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step295917 : Forces 13 101 13 [1,3,10,11,9,7,12,0,5,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step295918 : Forces 13 101 13 [1,3,10,11,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step295919 : Forces 13 101 13 [1,3,10,11,9,7,0,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204830 : Forces 13 101 12 [1,3,10,11,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295917⟩, step295918⟩, True.intro⟩, step295919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295920 : Forces 13 101 13 [1,3,10,0,9,7,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437205 : Forces 13 101 16 [1,3,10,12,9,7,11,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437206 : Forces 13 101 16 [1,3,10,12,9,7,11,15,5,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step437207 : Forces 13 101 16 [1,3,10,12,9,7,11,0,5,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step416215 : Forces 13 101 15 [1,3,10,12,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437206⟩, True.intro⟩, step437207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373257 : Forces 13 101 14 [1,3,10,12,9,7,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416215
  decide +kernel

theorem step295921 : Forces 13 101 13 [1,3,10,12,9,7,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373257
  decide +kernel

theorem step437208 : Forces 13 101 16 [1,3,10,0,9,7,11,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437209 : Forces 13 101 16 [1,3,10,15,9,7,11,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step437210 : Forces 13 101 16 [1,3,10,0,9,7,11,12,5,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step416216 : Forces 13 101 15 [1,3,10,0,9,7,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step437208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373258 : Forces 13 101 14 [1,3,10,0,9,7,11,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416216
  decide +kernel

theorem step295922 : Forces 13 101 13 [1,3,10,0,9,7,11,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373258
  decide +kernel

theorem step295923 : Forces 13 101 13 [1,3,10,0,9,7,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204831 : Forces 13 101 12 [1,3,10,0,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295922⟩, True.intro⟩, step295923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204832 : Forces 13 101 12 [1,3,10,0,9,7,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204833 : Forces 13 101 12 [1,3,10,0,9,7,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129881 : Forces 13 101 11 [1,3,10,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204830⟩, True.intro⟩, True.intro⟩, step204831⟩, step204832⟩, True.intro⟩, step204833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204834 : Forces 13 101 12 [1,3,0,10,9,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step295924 : Forces 13 101 13 [1,3,11,10,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step295925 : Forces 13 101 13 [1,3,11,10,9,7,12,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step295926 : Forces 13 101 13 [1,3,11,10,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step295927 : Forces 13 101 13 [1,3,11,10,9,7,0,0,5,12,6,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step204835 : Forces 13 101 12 [1,3,11,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295925⟩, step295926⟩, True.intro⟩, step295927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295928 : Forces 13 101 13 [1,3,0,10,9,7,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295929 : Forces 13 101 13 [1,3,12,10,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step373259 : Forces 13 101 14 [1,3,0,10,9,7,11,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373260 : Forces 13 101 14 [1,3,13,10,9,7,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step373261 : Forces 13 101 14 [1,3,0,10,9,7,11,12,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step295930 : Forces 13 101 13 [1,3,0,10,9,7,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step373259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295931 : Forces 13 101 13 [1,3,0,10,9,7,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204836 : Forces 13 101 12 [1,3,0,10,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295930⟩, True.intro⟩, step295931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204837 : Forces 13 101 12 [1,3,0,10,9,7,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204838 : Forces 13 101 12 [1,3,0,10,9,7,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step129882 : Forces 13 101 11 [1,3,0,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204836⟩, step204837⟩, True.intro⟩, step204838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204839 : Forces 13 101 12 [1,3,0,0,9,7,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step295932 : Forces 13 101 13 [1,3,11,0,9,7,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step295933 : Forces 13 101 13 [1,3,11,12,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step295934 : Forces 13 101 13 [1,3,11,0,9,7,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295935 : Forces 13 101 13 [1,3,11,0,9,7,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step204840 : Forces 13 101 12 [1,3,11,0,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295934⟩, True.intro⟩, step295935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295936 : Forces 13 101 13 [1,3,0,11,9,7,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295937 : Forces 13 101 13 [1,3,12,11,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step295938 : Forces 13 101 13 [1,3,0,11,9,7,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295939 : Forces 13 101 13 [1,3,0,11,9,7,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204841 : Forces 13 101 12 [1,3,0,11,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295938⟩, True.intro⟩, step295939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204842 : Forces 13 101 12 [1,3,0,0,9,7,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204843 : Forces 13 101 12 [1,3,0,0,9,7,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129883 : Forces 13 101 11 [1,3,0,0,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204840⟩, step204841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204842⟩, True.intro⟩, step204843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204844 : Forces 13 101 12 [1,3,0,0,9,7,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204845 : Forces 13 101 12 [1,3,11,0,9,7,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295940 : Forces 13 101 13 [1,3,0,11,9,7,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295941 : Forces 13 101 13 [1,3,12,11,9,7,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295942 : Forces 13 101 13 [1,3,0,11,9,7,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295943 : Forces 13 101 13 [1,3,0,11,9,7,0,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204846 : Forces 13 101 12 [1,3,0,11,9,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295942⟩, True.intro⟩, True.intro⟩, step295943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295944 : Forces 13 101 13 [1,3,0,0,9,7,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295945 : Forces 13 101 13 [1,3,12,0,9,7,11,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295946 : Forces 13 101 13 [1,3,0,12,9,7,11,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step295947 : Forces 13 101 13 [1,3,0,0,9,7,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204847 : Forces 13 101 12 [1,3,0,0,9,7,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295945⟩, step295946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204848 : Forces 13 101 12 [1,3,0,0,9,7,0,10,5,11,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129884 : Forces 13 101 11 [1,3,0,0,9,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204845⟩, step204846⟩, True.intro⟩, True.intro⟩, step204847⟩, True.intro⟩, True.intro⟩, step204848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129885 : Forces 13 101 11 [1,3,0,0,9,7,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step71624 : Forces 13 101 10 [1,3,0,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129881⟩, step129882⟩, True.intro⟩, True.intro⟩, step129883⟩, step129884⟩, True.intro⟩, step129885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129886 : Forces 13 101 11 [1,3,0,0,0,7,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step204849 : Forces 13 101 12 [1,3,10,0,0,7,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step295948 : Forces 13 101 13 [1,3,10,11,0,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437211 : Forces 13 101 16 [1,3,10,11,12,7,9,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437212 : Forces 13 101 16 [1,3,10,11,12,7,9,15,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step437213 : Forces 13 101 16 [1,3,10,11,12,7,9,0,5,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step416217 : Forces 13 101 15 [1,3,10,11,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437212⟩, True.intro⟩, step437213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373262 : Forces 13 101 14 [1,3,10,11,12,7,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416217
  decide +kernel

theorem step295949 : Forces 13 101 13 [1,3,10,11,12,7,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373262
  decide +kernel

theorem step295950 : Forces 13 101 13 [1,3,10,11,0,7,9,12,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step295951 : Forces 13 101 13 [1,3,10,11,0,7,9,0,5,12,6,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step204850 : Forces 13 101 12 [1,3,10,11,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295949⟩, True.intro⟩, True.intro⟩, step295950⟩, True.intro⟩, step295951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295952 : Forces 13 101 13 [1,3,10,0,11,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437214 : Forces 13 101 16 [1,3,10,12,11,7,9,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437215 : Forces 13 101 16 [1,3,10,12,11,7,9,15,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step437216 : Forces 13 101 16 [1,3,10,12,11,7,9,0,5,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step416218 : Forces 13 101 15 [1,3,10,12,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437215⟩, True.intro⟩, step437216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373263 : Forces 13 101 14 [1,3,10,12,11,7,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416218
  decide +kernel

theorem step295953 : Forces 13 101 13 [1,3,10,12,11,7,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373263
  decide +kernel

theorem step437217 : Forces 13 101 16 [1,3,10,0,11,7,9,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437218 : Forces 13 101 16 [1,3,10,15,11,7,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step437219 : Forces 13 101 16 [1,3,10,0,11,7,9,12,5,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step416219 : Forces 13 101 15 [1,3,10,0,11,7,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step437217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373264 : Forces 13 101 14 [1,3,10,0,11,7,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416219
  decide +kernel

theorem step295954 : Forces 13 101 13 [1,3,10,0,11,7,9,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373264
  decide +kernel

theorem step295955 : Forces 13 101 13 [1,3,10,0,11,7,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204851 : Forces 13 101 12 [1,3,10,0,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295954⟩, True.intro⟩, step295955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204852 : Forces 13 101 12 [1,3,10,0,0,7,9,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204853 : Forces 13 101 12 [1,3,10,0,0,7,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129887 : Forces 13 101 11 [1,3,10,0,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204850⟩, step204851⟩, True.intro⟩, True.intro⟩, step204852⟩, True.intro⟩, step204853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204854 : Forces 13 101 12 [1,3,0,10,0,7,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295956 : Forces 13 101 13 [1,3,11,10,0,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step373265 : Forces 13 101 14 [1,3,11,10,12,7,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step373266 : Forces 13 101 14 [1,3,11,10,12,7,9,13,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step373267 : Forces 13 101 14 [1,3,11,10,12,7,9,0,5,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step295957 : Forces 13 101 13 [1,3,11,10,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step373265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373266⟩, True.intro⟩, step373267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295958 : Forces 13 101 13 [1,3,11,10,0,7,9,12,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step295959 : Forces 13 101 13 [1,3,11,10,0,7,9,0,5,12,6,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step204855 : Forces 13 101 12 [1,3,11,10,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295957⟩, True.intro⟩, True.intro⟩, step295958⟩, True.intro⟩, step295959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295960 : Forces 13 101 13 [1,3,0,10,11,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295961 : Forces 13 101 13 [1,3,12,10,11,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295962 : Forces 13 101 13 [1,3,0,10,11,7,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step295963 : Forces 13 101 13 [1,3,0,10,11,7,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204856 : Forces 13 101 12 [1,3,0,10,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295962⟩, True.intro⟩, step295963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204857 : Forces 13 101 12 [1,3,0,10,0,7,9,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204858 : Forces 13 101 12 [1,3,0,10,0,7,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129888 : Forces 13 101 11 [1,3,0,10,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204855⟩, True.intro⟩, step204856⟩, True.intro⟩, True.intro⟩, step204857⟩, True.intro⟩, step204858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204859 : Forces 13 101 12 [1,3,0,0,10,7,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step295964 : Forces 13 101 13 [1,3,11,0,10,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step295965 : Forces 13 101 13 [1,3,11,12,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step295966 : Forces 13 101 13 [1,3,11,0,10,7,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295967 : Forces 13 101 13 [1,3,11,0,10,7,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204860 : Forces 13 101 12 [1,3,11,0,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295966⟩, True.intro⟩, step295967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295968 : Forces 13 101 13 [1,3,0,11,10,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295969 : Forces 13 101 13 [1,3,12,11,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295970 : Forces 13 101 13 [1,3,0,11,10,7,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295971 : Forces 13 101 13 [1,3,0,11,10,7,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204861 : Forces 13 101 12 [1,3,0,11,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295970⟩, True.intro⟩, step295971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204862 : Forces 13 101 12 [1,3,0,0,10,7,9,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204863 : Forces 13 101 12 [1,3,0,0,10,7,9,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129889 : Forces 13 101 11 [1,3,0,0,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204860⟩, step204861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204862⟩, True.intro⟩, step204863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204864 : Forces 13 101 12 [1,3,0,0,0,7,9,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204865 : Forces 13 101 12 [1,3,11,0,0,7,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295972 : Forces 13 101 13 [1,3,0,11,0,7,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295973 : Forces 13 101 13 [1,3,12,11,0,7,9,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295974 : Forces 13 101 13 [1,3,0,11,12,7,9,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step295975 : Forces 13 101 13 [1,3,0,11,0,7,9,10,5,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step204866 : Forces 13 101 12 [1,3,0,11,0,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295973⟩, True.intro⟩, step295974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295976 : Forces 13 101 13 [1,3,0,0,11,7,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295977 : Forces 13 101 13 [1,3,12,0,11,7,9,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373268 : Forces 13 101 14 [1,3,0,12,11,7,9,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373269 : Forces 13 101 14 [1,3,13,12,11,7,9,10,5,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step373270 : Forces 13 101 14 [1,3,0,12,11,7,9,10,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step295978 : Forces 13 101 13 [1,3,0,12,11,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295979 : Forces 13 101 13 [1,3,0,0,11,7,9,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204867 : Forces 13 101 12 [1,3,0,0,11,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295977⟩, step295978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204868 : Forces 13 101 12 [1,3,0,0,0,7,9,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129890 : Forces 13 101 11 [1,3,0,0,0,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204865⟩, step204866⟩, step204867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129891 : Forces 13 101 11 [1,3,0,0,0,7,9,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step71625 : Forces 13 101 10 [1,3,0,0,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129887⟩, step129888⟩, step129889⟩, True.intro⟩, True.intro⟩, step129890⟩, True.intro⟩, step129891⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
