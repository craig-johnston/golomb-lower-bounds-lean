import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62838 : Forces 13 101 10 [1,3,0,0,0,6,0,0,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116256 : Forces 13 101 11 [1,3,9,0,0,6,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step116257 : Forces 13 101 11 [1,3,9,10,0,6,0,0,8,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step116258 : Forces 13 101 11 [1,3,9,0,10,6,0,0,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5a9444739c2108),(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step116259 : Forces 13 101 11 [1,3,9,0,0,6,10,0,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5a942108162108),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step185169 : Forces 13 101 12 [1,3,9,0,0,6,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step185170 : Forces 13 101 12 [1,3,9,11,0,6,0,10,8,0,2,5] [] Required := by
  refine priced 4 [(1,p 0xc94a4911ce61a2948),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step185171 : Forces 13 101 12 [1,3,9,0,11,6,0,10,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a50739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step185172 : Forces 13 101 12 [1,3,9,0,0,6,11,10,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x2d4a162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step185173 : Forces 13 101 12 [1,3,9,0,0,6,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116260 : Forces 13 101 11 [1,3,9,0,0,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step185169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185170⟩, step185171⟩, True.intro⟩, step185172⟩, True.intro⟩, True.intro⟩, step185173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116261 : Forces 13 101 11 [1,3,9,0,0,6,0,0,8,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62839 : Forces 13 101 10 [1,3,9,0,0,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116257⟩, step116258⟩, True.intro⟩, step116259⟩, step116260⟩, True.intro⟩, step116261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116262 : Forces 13 101 11 [1,3,0,9,0,6,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185174 : Forces 13 101 12 [1,3,10,9,0,6,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step185175 : Forces 13 101 12 [1,3,10,9,11,6,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step273264 : Forces 13 101 13 [1,3,10,9,0,6,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step273265 : Forces 13 101 13 [1,3,10,9,12,6,11,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step273266 : Forces 13 101 13 [1,3,10,9,0,6,11,12,8,0,2,5] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step273267 : Forces 13 101 13 [1,3,10,9,0,6,11,0,8,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step185176 : Forces 13 101 12 [1,3,10,9,0,6,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273265⟩, True.intro⟩, True.intro⟩, step273266⟩, True.intro⟩, step273267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185177 : Forces 13 101 12 [1,3,10,9,0,6,0,11,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step185178 : Forces 13 101 12 [1,3,10,9,0,6,0,0,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116263 : Forces 13 101 11 [1,3,10,9,0,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185175⟩, True.intro⟩, step185176⟩, step185177⟩, True.intro⟩, step185178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185179 : Forces 13 101 12 [1,3,0,9,10,6,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step185180 : Forces 13 101 12 [1,3,11,9,10,6,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step273268 : Forces 13 101 13 [1,3,0,9,10,6,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273269 : Forces 13 101 13 [1,3,12,9,10,6,11,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step360234 : Forces 13 101 14 [1,3,0,9,10,6,11,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360235 : Forces 13 101 14 [1,3,13,9,10,6,11,12,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step360236 : Forces 13 101 14 [1,3,0,9,10,6,11,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273270 : Forces 13 101 13 [1,3,0,9,10,6,11,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273271 : Forces 13 101 13 [1,3,0,9,10,6,11,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185181 : Forces 13 101 12 [1,3,0,9,10,6,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273270⟩, True.intro⟩, step273271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185182 : Forces 13 101 12 [1,3,0,9,10,6,0,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185183 : Forces 13 101 12 [1,3,0,9,10,6,0,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116264 : Forces 13 101 11 [1,3,0,9,10,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185181⟩, step185182⟩, True.intro⟩, step185183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185184 : Forces 13 101 12 [1,3,0,9,0,6,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step273272 : Forces 13 101 13 [1,3,11,9,0,6,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step273273 : Forces 13 101 13 [1,3,11,9,12,6,10,0,8,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step273274 : Forces 13 101 13 [1,3,11,9,0,6,10,12,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step273275 : Forces 13 101 13 [1,3,11,9,0,6,10,0,8,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185185 : Forces 13 101 12 [1,3,11,9,0,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273273⟩, True.intro⟩, True.intro⟩, step273274⟩, True.intro⟩, step273275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273276 : Forces 13 101 13 [1,3,0,9,11,6,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273277 : Forces 13 101 13 [1,3,12,9,11,6,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273278 : Forces 13 101 13 [1,3,0,9,11,6,10,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273279 : Forces 13 101 13 [1,3,0,9,11,6,10,0,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step185186 : Forces 13 101 12 [1,3,0,9,11,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273278⟩, True.intro⟩, step273279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273280 : Forces 13 101 13 [1,3,0,9,0,6,10,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273281 : Forces 13 101 13 [1,3,12,9,0,6,10,11,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step273282 : Forces 13 101 13 [1,3,0,9,12,6,10,11,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step273283 : Forces 13 101 13 [1,3,0,9,0,6,10,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185187 : Forces 13 101 12 [1,3,0,9,0,6,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273281⟩, True.intro⟩, step273282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273284 : Forces 13 101 13 [1,3,0,9,0,6,10,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273285 : Forces 13 101 13 [1,3,12,9,0,6,10,0,8,11,2,5] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step273286 : Forces 13 101 13 [1,3,0,9,12,6,10,0,8,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step273287 : Forces 13 101 13 [1,3,0,9,0,6,10,12,8,11,2,5] [] Required := by
  refine priced 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(666,p 0x162948)] ?_
  decide +kernel

theorem step185188 : Forces 13 101 12 [1,3,0,9,0,6,10,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step273284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273285⟩, True.intro⟩, step273286⟩, True.intro⟩, True.intro⟩, step273287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116265 : Forces 13 101 11 [1,3,0,9,0,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185185⟩, True.intro⟩, step185186⟩, True.intro⟩, True.intro⟩, step185187⟩, True.intro⟩, step185188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185189 : Forces 13 101 12 [1,3,0,9,0,6,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step273288 : Forces 13 101 13 [1,3,11,9,0,6,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step273289 : Forces 13 101 13 [1,3,11,9,12,6,0,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step273290 : Forces 13 101 13 [1,3,11,9,0,6,12,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273291 : Forces 13 101 13 [1,3,11,9,0,6,0,10,8,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185190 : Forces 13 101 12 [1,3,11,9,0,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273289⟩, True.intro⟩, step273290⟩, True.intro⟩, True.intro⟩, step273291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273292 : Forces 13 101 13 [1,3,0,9,11,6,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273293 : Forces 13 101 13 [1,3,12,9,11,6,0,10,8,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step273294 : Forces 13 101 13 [1,3,0,9,11,6,12,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273295 : Forces 13 101 13 [1,3,0,9,11,6,0,10,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185191 : Forces 13 101 12 [1,3,0,9,11,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273294⟩, True.intro⟩, True.intro⟩, step273295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273296 : Forces 13 101 13 [1,3,0,9,0,6,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273297 : Forces 13 101 13 [1,3,12,9,0,6,11,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step273298 : Forces 13 101 13 [1,3,0,9,12,6,11,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step273299 : Forces 13 101 13 [1,3,0,9,0,6,11,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step185192 : Forces 13 101 12 [1,3,0,9,0,6,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273297⟩, True.intro⟩, step273298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185193 : Forces 13 101 12 [1,3,0,9,0,6,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116266 : Forces 13 101 11 [1,3,0,9,0,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step185189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185190⟩, True.intro⟩, step185191⟩, True.intro⟩, step185192⟩, True.intro⟩, True.intro⟩, step185193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116267 : Forces 13 101 11 [1,3,0,9,0,6,0,0,8,10,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x4d11ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62840 : Forces 13 101 10 [1,3,0,9,0,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116263⟩, True.intro⟩, step116264⟩, True.intro⟩, step116265⟩, step116266⟩, True.intro⟩, step116267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116268 : Forces 13 101 11 [1,3,0,0,9,6,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step185194 : Forces 13 101 12 [1,3,10,0,9,6,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step185195 : Forces 13 101 12 [1,3,10,11,9,6,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step185196 : Forces 13 101 12 [1,3,10,0,9,6,11,0,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a5084202108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step273300 : Forces 13 101 13 [1,3,10,0,9,6,0,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step273301 : Forces 13 101 13 [1,3,10,12,9,6,0,11,8,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step273302 : Forces 13 101 13 [1,3,10,0,9,6,12,11,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step273303 : Forces 13 101 13 [1,3,10,0,9,6,0,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185197 : Forces 13 101 12 [1,3,10,0,9,6,0,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273301⟩, True.intro⟩, True.intro⟩, step273302⟩, True.intro⟩, True.intro⟩, step273303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185198 : Forces 13 101 12 [1,3,10,0,9,6,0,0,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116269 : Forces 13 101 11 [1,3,10,0,9,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185195⟩, True.intro⟩, True.intro⟩, step185196⟩, step185197⟩, True.intro⟩, step185198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185199 : Forces 13 101 12 [1,3,0,10,9,6,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step185200 : Forces 13 101 12 [1,3,11,10,9,6,0,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step273304 : Forces 13 101 13 [1,3,0,10,9,6,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273305 : Forces 13 101 13 [1,3,12,10,9,6,11,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step360237 : Forces 13 101 14 [1,3,0,10,9,6,11,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360238 : Forces 13 101 14 [1,3,13,10,9,6,11,12,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step360239 : Forces 13 101 14 [1,3,0,10,9,6,11,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273306 : Forces 13 101 13 [1,3,0,10,9,6,11,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step360237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273307 : Forces 13 101 13 [1,3,0,10,9,6,11,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185201 : Forces 13 101 12 [1,3,0,10,9,6,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273306⟩, True.intro⟩, step273307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185202 : Forces 13 101 12 [1,3,0,10,9,6,0,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185203 : Forces 13 101 12 [1,3,0,10,9,6,0,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116270 : Forces 13 101 11 [1,3,0,10,9,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185201⟩, step185202⟩, True.intro⟩, step185203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185204 : Forces 13 101 12 [1,3,0,0,9,6,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185205 : Forces 13 101 12 [1,3,11,0,9,6,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step273308 : Forces 13 101 13 [1,3,0,11,9,6,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273309 : Forces 13 101 13 [1,3,12,11,9,6,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273310 : Forces 13 101 13 [1,3,0,11,9,6,10,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273311 : Forces 13 101 13 [1,3,0,11,9,6,10,0,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185206 : Forces 13 101 12 [1,3,0,11,9,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273310⟩, True.intro⟩, step273311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273312 : Forces 13 101 13 [1,3,0,0,9,6,10,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273313 : Forces 13 101 13 [1,3,12,0,9,6,10,11,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273314 : Forces 13 101 13 [1,3,0,12,9,6,10,11,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step273315 : Forces 13 101 13 [1,3,0,0,9,6,10,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185207 : Forces 13 101 12 [1,3,0,0,9,6,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273313⟩, step273314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185208 : Forces 13 101 12 [1,3,0,0,9,6,10,0,8,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step116271 : Forces 13 101 11 [1,3,0,0,9,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185205⟩, step185206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185207⟩, True.intro⟩, step185208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185209 : Forces 13 101 12 [1,3,0,0,9,6,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step185210 : Forces 13 101 12 [1,3,11,0,9,6,0,10,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step273316 : Forces 13 101 13 [1,3,0,11,9,6,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273317 : Forces 13 101 13 [1,3,12,11,9,6,0,10,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273318 : Forces 13 101 13 [1,3,0,11,9,6,12,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step273319 : Forces 13 101 13 [1,3,0,11,9,6,0,10,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step185211 : Forces 13 101 12 [1,3,0,11,9,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273318⟩, True.intro⟩, True.intro⟩, step273319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273320 : Forces 13 101 13 [1,3,0,0,9,6,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273321 : Forces 13 101 13 [1,3,12,0,9,6,11,10,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273322 : Forces 13 101 13 [1,3,0,12,9,6,11,10,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step273323 : Forces 13 101 13 [1,3,0,0,9,6,11,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step185212 : Forces 13 101 12 [1,3,0,0,9,6,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273321⟩, step273322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185213 : Forces 13 101 12 [1,3,0,0,9,6,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116272 : Forces 13 101 11 [1,3,0,0,9,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step185209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185210⟩, step185211⟩, True.intro⟩, True.intro⟩, step185212⟩, True.intro⟩, True.intro⟩, step185213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116273 : Forces 13 101 11 [1,3,0,0,9,6,0,0,8,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] ?_
  decide +kernel

theorem step62841 : Forces 13 101 10 [1,3,0,0,9,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116269⟩, step116270⟩, True.intro⟩, True.intro⟩, step116271⟩, step116272⟩, True.intro⟩, step116273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116274 : Forces 13 101 11 [1,3,0,0,0,6,9,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step185214 : Forces 13 101 12 [1,3,10,0,0,6,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step185215 : Forces 13 101 12 [1,3,10,11,0,6,9,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step185216 : Forces 13 101 12 [1,3,10,0,11,6,9,0,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a5084202108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step273324 : Forces 13 101 13 [1,3,10,0,0,6,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step273325 : Forces 13 101 13 [1,3,10,12,0,6,9,11,8,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step273326 : Forces 13 101 13 [1,3,10,0,12,6,9,11,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step273327 : Forces 13 101 13 [1,3,10,0,0,6,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185217 : Forces 13 101 12 [1,3,10,0,0,6,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273325⟩, step273326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185218 : Forces 13 101 12 [1,3,10,0,0,6,9,0,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116275 : Forces 13 101 11 [1,3,10,0,0,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185215⟩, step185216⟩, True.intro⟩, True.intro⟩, step185217⟩, True.intro⟩, step185218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185219 : Forces 13 101 12 [1,3,0,10,0,6,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185220 : Forces 13 101 12 [1,3,11,10,0,6,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273328 : Forces 13 101 13 [1,3,0,10,11,6,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273329 : Forces 13 101 13 [1,3,12,10,11,6,9,0,8,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273330 : Forces 13 101 13 [1,3,0,10,11,6,9,12,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step273331 : Forces 13 101 13 [1,3,0,10,11,6,9,0,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step185221 : Forces 13 101 12 [1,3,0,10,11,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273330⟩, True.intro⟩, step273331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273332 : Forces 13 101 13 [1,3,0,10,0,6,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273333 : Forces 13 101 13 [1,3,12,10,0,6,9,11,8,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step273334 : Forces 13 101 13 [1,3,0,10,12,6,9,11,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273335 : Forces 13 101 13 [1,3,0,10,0,6,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185222 : Forces 13 101 12 [1,3,0,10,0,6,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273333⟩, True.intro⟩, step273334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273336 : Forces 13 101 13 [1,3,0,10,0,6,9,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273337 : Forces 13 101 13 [1,3,12,10,0,6,9,0,8,11,2,5] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step273338 : Forces 13 101 13 [1,3,0,10,12,6,9,0,8,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step273339 : Forces 13 101 13 [1,3,0,10,0,6,9,12,8,11,2,5] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step185223 : Forces 13 101 12 [1,3,0,10,0,6,9,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step273336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273337⟩, True.intro⟩, step273338⟩, True.intro⟩, True.intro⟩, step273339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116276 : Forces 13 101 11 [1,3,0,10,0,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185220⟩, True.intro⟩, step185221⟩, True.intro⟩, True.intro⟩, step185222⟩, True.intro⟩, step185223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185224 : Forces 13 101 12 [1,3,0,0,10,6,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185225 : Forces 13 101 12 [1,3,11,0,10,6,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273340 : Forces 13 101 13 [1,3,0,11,10,6,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273341 : Forces 13 101 13 [1,3,12,11,10,6,9,0,8,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273342 : Forces 13 101 13 [1,3,0,11,10,6,9,12,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step273343 : Forces 13 101 13 [1,3,0,11,10,6,9,0,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step185226 : Forces 13 101 12 [1,3,0,11,10,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step273340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273342⟩, True.intro⟩, step273343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273344 : Forces 13 101 13 [1,3,0,0,10,6,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273345 : Forces 13 101 13 [1,3,12,0,10,6,9,11,8,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273346 : Forces 13 101 13 [1,3,0,12,10,6,9,11,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273347 : Forces 13 101 13 [1,3,0,0,10,6,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185227 : Forces 13 101 12 [1,3,0,0,10,6,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step273344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273345⟩, step273346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185228 : Forces 13 101 12 [1,3,0,0,10,6,9,0,8,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step116277 : Forces 13 101 11 [1,3,0,0,10,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step185224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185225⟩, step185226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185227⟩, True.intro⟩, step185228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185229 : Forces 13 101 12 [1,3,0,0,0,6,9,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185230 : Forces 13 101 12 [1,3,11,0,0,6,9,10,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273348 : Forces 13 101 13 [1,3,0,11,0,6,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273349 : Forces 13 101 13 [1,3,12,11,0,6,9,10,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step273350 : Forces 13 101 13 [1,3,0,11,12,6,9,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step273351 : Forces 13 101 13 [1,3,0,11,0,6,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185231 : Forces 13 101 12 [1,3,0,11,0,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273349⟩, True.intro⟩, step273350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273352 : Forces 13 101 13 [1,3,0,0,11,6,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273353 : Forces 13 101 13 [1,3,12,0,11,6,9,10,8,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360240 : Forces 13 101 14 [1,3,0,12,11,6,9,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360241 : Forces 13 101 14 [1,3,13,12,11,6,9,10,8,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step360242 : Forces 13 101 14 [1,3,0,12,11,6,9,10,8,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step273354 : Forces 13 101 13 [1,3,0,12,11,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step360240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273355 : Forces 13 101 13 [1,3,0,0,11,6,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185232 : Forces 13 101 12 [1,3,0,0,11,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step273352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273353⟩, step273354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185233 : Forces 13 101 12 [1,3,0,0,0,6,9,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116278 : Forces 13 101 11 [1,3,0,0,0,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step185229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185230⟩, step185231⟩, step185232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116279 : Forces 13 101 11 [1,3,0,0,0,6,9,0,8,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step62842 : Forces 13 101 10 [1,3,0,0,0,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step116274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116275⟩, step116276⟩, step116277⟩, True.intro⟩, True.intro⟩, step116278⟩, True.intro⟩, step116279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116280 : Forces 13 101 11 [1,3,0,0,0,6,0,9,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step185234 : Forces 13 101 12 [1,3,10,0,0,6,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step273356 : Forces 13 101 13 [1,3,10,11,0,6,0,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step434611 : Forces 13 101 16 [1,3,10,11,12,6,0,9,8,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step434612 : Forces 13 101 16 [1,3,10,11,12,6,15,9,8,0,2,5] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step434613 : Forces 13 101 16 [1,3,10,11,12,6,0,9,8,15,2,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409576 : Forces 13 101 15 [1,3,10,11,12,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step434611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434612⟩, True.intro⟩, True.intro⟩, step434613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360243 : Forces 13 101 14 [1,3,10,11,12,6,0,9,8,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409576
  decide +kernel

theorem step273357 : Forces 13 101 13 [1,3,10,11,12,6,0,9,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360243
  decide +kernel

theorem step273358 : Forces 13 101 13 [1,3,10,11,0,6,12,9,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step273359 : Forces 13 101 13 [1,3,10,11,0,6,0,9,8,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step185235 : Forces 13 101 12 [1,3,10,11,0,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273357⟩, True.intro⟩, step273358⟩, True.intro⟩, True.intro⟩, step273359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185236 : Forces 13 101 12 [1,3,10,0,11,6,0,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185237 : Forces 13 101 12 [1,3,10,0,0,6,11,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185238 : Forces 13 101 12 [1,3,10,0,0,6,0,9,8,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116281 : Forces 13 101 11 [1,3,10,0,0,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step185234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185235⟩, step185236⟩, True.intro⟩, step185237⟩, True.intro⟩, True.intro⟩, step185238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185239 : Forces 13 101 12 [1,3,0,10,0,6,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step273360 : Forces 13 101 13 [1,3,11,10,0,6,0,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step273361 : Forces 13 101 13 [1,3,11,10,12,6,0,9,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step273362 : Forces 13 101 13 [1,3,11,10,0,6,12,9,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step273363 : Forces 13 101 13 [1,3,11,10,0,6,0,9,8,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185240 : Forces 13 101 12 [1,3,11,10,0,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273361⟩, True.intro⟩, step273362⟩, True.intro⟩, True.intro⟩, step273363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185241 : Forces 13 101 12 [1,3,0,10,11,6,0,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185242 : Forces 13 101 12 [1,3,0,10,0,6,11,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185243 : Forces 13 101 12 [1,3,0,10,0,6,0,9,8,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116282 : Forces 13 101 11 [1,3,0,10,0,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step185239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185240⟩, True.intro⟩, step185241⟩, True.intro⟩, step185242⟩, True.intro⟩, True.intro⟩, step185243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185244 : Forces 13 101 12 [1,3,0,0,10,6,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step273364 : Forces 13 101 13 [1,3,11,0,10,6,0,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step273365 : Forces 13 101 13 [1,3,11,12,10,6,0,9,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step360244 : Forces 13 101 14 [1,3,11,0,10,6,12,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360245 : Forces 13 101 14 [1,3,11,13,10,6,12,9,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step360246 : Forces 13 101 14 [1,3,11,0,10,6,12,9,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step273366 : Forces 13 101 13 [1,3,11,0,10,6,12,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step360244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273367 : Forces 13 101 13 [1,3,11,0,10,6,0,9,8,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185245 : Forces 13 101 12 [1,3,11,0,10,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273365⟩, True.intro⟩, True.intro⟩, step273366⟩, True.intro⟩, True.intro⟩, step273367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273368 : Forces 13 101 13 [1,3,0,11,10,6,0,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273369 : Forces 13 101 13 [1,3,12,11,10,6,0,9,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step273370 : Forces 13 101 13 [1,3,0,11,10,6,12,9,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step273371 : Forces 13 101 13 [1,3,0,11,10,6,0,9,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step185246 : Forces 13 101 12 [1,3,0,11,10,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273370⟩, True.intro⟩, True.intro⟩, step273371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185247 : Forces 13 101 12 [1,3,0,0,10,6,11,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185248 : Forces 13 101 12 [1,3,0,0,10,6,0,9,8,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step116283 : Forces 13 101 11 [1,3,0,0,10,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step185244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185245⟩, step185246⟩, True.intro⟩, True.intro⟩, step185247⟩, True.intro⟩, True.intro⟩, step185248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185249 : Forces 13 101 12 [1,3,0,0,0,6,10,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step273372 : Forces 13 101 13 [1,3,11,0,0,6,10,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step273373 : Forces 13 101 13 [1,3,11,12,0,6,10,9,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360247 : Forces 13 101 14 [1,3,11,0,12,6,10,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360248 : Forces 13 101 14 [1,3,11,13,12,6,10,9,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step360249 : Forces 13 101 14 [1,3,11,0,12,6,10,9,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step273374 : Forces 13 101 13 [1,3,11,0,12,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step360247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273375 : Forces 13 101 13 [1,3,11,0,0,6,10,9,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185250 : Forces 13 101 12 [1,3,11,0,0,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273373⟩, step273374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273376 : Forces 13 101 13 [1,3,0,11,0,6,10,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273377 : Forces 13 101 13 [1,3,12,11,0,6,10,9,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360250 : Forces 13 101 14 [1,3,0,11,12,6,10,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360251 : Forces 13 101 14 [1,3,13,11,12,6,10,9,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360252 : Forces 13 101 14 [1,3,0,11,12,6,10,9,8,13,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step273378 : Forces 13 101 13 [1,3,0,11,12,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step360250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273379 : Forces 13 101 13 [1,3,0,11,0,6,10,9,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185251 : Forces 13 101 12 [1,3,0,11,0,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step273376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273377⟩, True.intro⟩, step273378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185252 : Forces 13 101 12 [1,3,0,0,11,6,10,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185253 : Forces 13 101 12 [1,3,0,0,0,6,10,9,8,11,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116284 : Forces 13 101 11 [1,3,0,0,0,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step185249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185250⟩, step185251⟩, step185252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116285 : Forces 13 101 11 [1,3,0,0,0,6,0,9,8,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62843 : Forces 13 101 10 [1,3,0,0,0,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step116280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116281⟩, step116282⟩, step116283⟩, True.intro⟩, step116284⟩, True.intro⟩, True.intro⟩, step116285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62844 : Forces 13 101 10 [1,3,0,0,0,6,0,0,8,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29514 : Forces 13 101 9 [1,3,0,0,0,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step62838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62839⟩, step62840⟩, step62841⟩, True.intro⟩, step62842⟩, step62843⟩, True.intro⟩, step62844⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
