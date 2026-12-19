import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88026 : Forces 13 101 10 [1,6,0,8,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step150216 : Forces 13 101 11 [1,6,9,8,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step150217 : Forces 13 101 11 [1,6,9,8,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step229192 : Forces 13 101 12 [1,6,9,8,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step229193 : Forces 13 101 12 [1,6,9,8,11,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step322979 : Forces 13 101 13 [1,6,9,8,0,4,10,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step322980 : Forces 13 101 13 [1,6,9,8,12,4,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step322981 : Forces 13 101 13 [1,6,9,8,0,4,10,11,12,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step322982 : Forces 13 101 13 [1,6,9,8,0,4,10,11,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229194 : Forces 13 101 12 [1,6,9,8,0,4,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step322979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322981⟩, step322982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322983 : Forces 13 101 13 [1,6,9,8,0,4,10,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step322984 : Forces 13 101 13 [1,6,9,8,12,4,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step322985 : Forces 13 101 13 [1,6,9,8,0,4,10,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step322986 : Forces 13 101 13 [1,6,9,8,0,4,10,0,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229195 : Forces 13 101 12 [1,6,9,8,0,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step322983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322984⟩, True.intro⟩, True.intro⟩, step322985⟩, True.intro⟩, step322986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229196 : Forces 13 101 12 [1,6,9,8,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150218 : Forces 13 101 11 [1,6,9,8,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229193⟩, True.intro⟩, True.intro⟩, step229194⟩, step229195⟩, step229196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229197 : Forces 13 101 12 [1,6,9,8,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229198 : Forces 13 101 12 [1,6,9,8,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229199 : Forces 13 101 12 [1,6,9,8,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step322987 : Forces 13 101 13 [1,6,9,8,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step322988 : Forces 13 101 13 [1,6,9,8,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step322989 : Forces 13 101 13 [1,6,9,8,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step322990 : Forces 13 101 13 [1,6,9,8,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229200 : Forces 13 101 12 [1,6,9,8,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step322987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322988⟩, True.intro⟩, step322989⟩, True.intro⟩, True.intro⟩, step322990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229201 : Forces 13 101 12 [1,6,9,8,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150219 : Forces 13 101 11 [1,6,9,8,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229198⟩, True.intro⟩, step229199⟩, True.intro⟩, step229200⟩, step229201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229202 : Forces 13 101 12 [1,6,9,8,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229203 : Forces 13 101 12 [1,6,9,8,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229204 : Forces 13 101 12 [1,6,9,8,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step322991 : Forces 13 101 13 [1,6,9,8,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step322992 : Forces 13 101 13 [1,6,9,8,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step322993 : Forces 13 101 13 [1,6,9,8,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step322994 : Forces 13 101 13 [1,6,9,8,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229205 : Forces 13 101 12 [1,6,9,8,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step322991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322992⟩, True.intro⟩, step322993⟩, True.intro⟩, True.intro⟩, step322994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229206 : Forces 13 101 12 [1,6,9,8,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150220 : Forces 13 101 11 [1,6,9,8,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229203⟩, True.intro⟩, step229204⟩, step229205⟩, True.intro⟩, step229206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150221 : Forces 13 101 11 [1,6,9,8,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88027 : Forces 13 101 10 [1,6,9,8,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150217⟩, True.intro⟩, step150218⟩, step150219⟩, step150220⟩, step150221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150222 : Forces 13 101 11 [1,6,0,8,9,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step150223 : Forces 13 101 11 [1,6,10,8,9,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step229207 : Forces 13 101 12 [1,6,0,8,9,4,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229208 : Forces 13 101 12 [1,6,11,8,9,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step229209 : Forces 13 101 12 [1,6,0,8,9,4,10,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step322995 : Forces 13 101 13 [1,6,0,8,9,4,10,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322996 : Forces 13 101 13 [1,6,12,8,9,4,10,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step322997 : Forces 13 101 13 [1,6,0,8,9,4,10,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step322998 : Forces 13 101 13 [1,6,0,8,9,4,10,0,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229210 : Forces 13 101 12 [1,6,0,8,9,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step322995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322997⟩, True.intro⟩, step322998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229211 : Forces 13 101 12 [1,6,0,8,9,4,10,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150224 : Forces 13 101 11 [1,6,0,8,9,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229209⟩, step229210⟩, step229211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229212 : Forces 13 101 12 [1,6,0,8,9,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step229213 : Forces 13 101 12 [1,6,11,8,9,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step229214 : Forces 13 101 12 [1,6,0,8,9,4,11,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step229215 : Forces 13 101 12 [1,6,0,8,9,4,0,10,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step322999 : Forces 13 101 13 [1,6,0,8,9,4,0,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step323000 : Forces 13 101 13 [1,6,12,8,9,4,0,10,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x64b4a0990730839439c8)] ?_
  decide +kernel

theorem step323001 : Forces 13 101 13 [1,6,0,8,9,4,12,10,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step442155 : Forces 13 101 16 [1,6,0,8,9,4,0,10,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step442156 : Forces 13 101 16 [1,6,15,8,9,4,0,10,12,11,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step442157 : Forces 13 101 16 [1,6,0,8,9,4,15,10,12,11,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step426050 : Forces 13 101 15 [1,6,0,8,9,4,0,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step442155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390239 : Forces 13 101 14 [1,6,0,8,9,4,0,10,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426050
  decide +kernel

theorem step323002 : Forces 13 101 13 [1,6,0,8,9,4,0,10,12,11,3,2] [] Required := by
  refine advance 4 6 ?_ step390239
  decide +kernel

theorem step229216 : Forces 13 101 12 [1,6,0,8,9,4,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step322999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323001⟩, True.intro⟩, step323002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150225 : Forces 13 101 11 [1,6,0,8,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229214⟩, True.intro⟩, step229215⟩, step229216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229217 : Forces 13 101 12 [1,6,0,8,9,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step229218 : Forces 13 101 12 [1,6,11,8,9,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step323003 : Forces 13 101 13 [1,6,0,8,9,4,11,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323004 : Forces 13 101 13 [1,6,12,8,9,4,11,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426051 : Forces 13 101 15 [1,6,0,8,9,4,11,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426052 : Forces 13 101 15 [1,6,14,8,9,4,11,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step426053 : Forces 13 101 15 [1,6,0,8,9,4,11,12,10,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step390240 : Forces 13 101 14 [1,6,0,8,9,4,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step426051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323005 : Forces 13 101 13 [1,6,0,8,9,4,11,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390240
  decide +kernel

theorem step323006 : Forces 13 101 13 [1,6,0,8,9,4,11,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229219 : Forces 13 101 12 [1,6,0,8,9,4,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323005⟩, True.intro⟩, step323006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229220 : Forces 13 101 12 [1,6,0,8,9,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step229221 : Forces 13 101 12 [1,6,0,8,9,4,0,0,10,11,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step150226 : Forces 13 101 11 [1,6,0,8,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229219⟩, step229220⟩, True.intro⟩, step229221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150227 : Forces 13 101 11 [1,6,0,8,9,4,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88028 : Forces 13 101 10 [1,6,0,8,9,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150224⟩, step150225⟩, step150226⟩, step150227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150228 : Forces 13 101 11 [1,6,0,8,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step229222 : Forces 13 101 12 [1,6,10,8,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step229223 : Forces 13 101 12 [1,6,10,8,11,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step229224 : Forces 13 101 12 [1,6,10,8,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step323007 : Forces 13 101 13 [1,6,10,8,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323008 : Forces 13 101 13 [1,6,10,8,12,4,9,0,11,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step323009 : Forces 13 101 13 [1,6,10,8,0,4,9,12,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step323010 : Forces 13 101 13 [1,6,10,8,0,4,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229225 : Forces 13 101 12 [1,6,10,8,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323008⟩, True.intro⟩, True.intro⟩, step323009⟩, True.intro⟩, step323010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229226 : Forces 13 101 12 [1,6,10,8,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150229 : Forces 13 101 11 [1,6,10,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229223⟩, True.intro⟩, True.intro⟩, step229224⟩, step229225⟩, step229226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229227 : Forces 13 101 12 [1,6,0,8,10,4,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229228 : Forces 13 101 12 [1,6,11,8,10,4,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step323011 : Forces 13 101 13 [1,6,0,8,10,4,9,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323012 : Forces 13 101 13 [1,6,12,8,10,4,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step323013 : Forces 13 101 13 [1,6,0,8,10,4,9,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step323014 : Forces 13 101 13 [1,6,0,8,10,4,9,11,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step229229 : Forces 13 101 12 [1,6,0,8,10,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step323011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323013⟩, step323014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323015 : Forces 13 101 13 [1,6,0,8,10,4,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323016 : Forces 13 101 13 [1,6,12,8,10,4,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step323017 : Forces 13 101 13 [1,6,0,8,10,4,9,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step323018 : Forces 13 101 13 [1,6,0,8,10,4,9,0,11,12,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step229230 : Forces 13 101 12 [1,6,0,8,10,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323017⟩, True.intro⟩, step323018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229231 : Forces 13 101 12 [1,6,0,8,10,4,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150230 : Forces 13 101 11 [1,6,0,8,10,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229229⟩, step229230⟩, step229231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229232 : Forces 13 101 12 [1,6,0,8,0,4,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229233 : Forces 13 101 12 [1,6,11,8,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step229234 : Forces 13 101 12 [1,6,0,8,11,4,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step323019 : Forces 13 101 13 [1,6,0,8,0,4,9,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323020 : Forces 13 101 13 [1,6,12,8,0,4,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step426054 : Forces 13 101 15 [1,6,0,8,12,4,9,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426055 : Forces 13 101 15 [1,6,14,8,12,4,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step426056 : Forces 13 101 15 [1,6,0,8,12,4,9,10,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390241 : Forces 13 101 14 [1,6,0,8,12,4,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step426054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323021 : Forces 13 101 13 [1,6,0,8,12,4,9,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390241
  decide +kernel

theorem step323022 : Forces 13 101 13 [1,6,0,8,0,4,9,10,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step229235 : Forces 13 101 12 [1,6,0,8,0,4,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step323019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323020⟩, True.intro⟩, step323021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323023 : Forces 13 101 13 [1,6,0,8,0,4,9,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step323024 : Forces 13 101 13 [1,6,12,8,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step323025 : Forces 13 101 13 [1,6,0,8,12,4,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323026 : Forces 13 101 13 [1,6,0,8,0,4,9,10,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step229236 : Forces 13 101 12 [1,6,0,8,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step323023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323024⟩, True.intro⟩, step323025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150231 : Forces 13 101 11 [1,6,0,8,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229233⟩, True.intro⟩, step229234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229235⟩, step229236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229237 : Forces 13 101 12 [1,6,0,8,0,4,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step323027 : Forces 13 101 13 [1,6,11,8,0,4,9,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323028 : Forces 13 101 13 [1,6,11,8,12,4,9,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step323029 : Forces 13 101 13 [1,6,11,8,0,4,9,12,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step323030 : Forces 13 101 13 [1,6,11,8,0,4,9,0,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229238 : Forces 13 101 12 [1,6,11,8,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323028⟩, True.intro⟩, True.intro⟩, step323029⟩, True.intro⟩, step323030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323031 : Forces 13 101 13 [1,6,0,8,11,4,9,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323032 : Forces 13 101 13 [1,6,12,8,11,4,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step426057 : Forces 13 101 15 [1,6,0,8,11,4,9,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426058 : Forces 13 101 15 [1,6,14,8,11,4,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step426059 : Forces 13 101 15 [1,6,0,8,11,4,9,12,10,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step390242 : Forces 13 101 14 [1,6,0,8,11,4,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step426057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323033 : Forces 13 101 13 [1,6,0,8,11,4,9,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390242
  decide +kernel

theorem step323034 : Forces 13 101 13 [1,6,0,8,11,4,9,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229239 : Forces 13 101 12 [1,6,0,8,11,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323033⟩, True.intro⟩, step323034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323035 : Forces 13 101 13 [1,6,0,8,0,4,9,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323036 : Forces 13 101 13 [1,6,12,8,0,4,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step323037 : Forces 13 101 13 [1,6,0,8,12,4,9,11,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step426060 : Forces 13 101 15 [1,6,0,8,0,4,9,11,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426061 : Forces 13 101 15 [1,6,14,8,0,4,9,11,10,12,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step426062 : Forces 13 101 15 [1,6,0,8,14,4,9,11,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step390243 : Forces 13 101 14 [1,6,0,8,0,4,9,11,10,12,3,2] [] Required := by
  refine splitGap ?_ step426060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426061⟩, True.intro⟩, step426062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323038 : Forces 13 101 13 [1,6,0,8,0,4,9,11,10,12,3,2] [] Required := by
  refine advance 5 7 ?_ step390243
  decide +kernel

theorem step229240 : Forces 13 101 12 [1,6,0,8,0,4,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step323035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323036⟩, True.intro⟩, step323037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323039 : Forces 13 101 13 [1,6,0,8,0,4,9,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step323040 : Forces 13 101 13 [1,6,12,8,0,4,9,0,10,11,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step323041 : Forces 13 101 13 [1,6,0,8,12,4,9,0,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323042 : Forces 13 101 13 [1,6,0,8,0,4,9,12,10,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step229241 : Forces 13 101 12 [1,6,0,8,0,4,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step323039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323040⟩, True.intro⟩, step323041⟩, True.intro⟩, True.intro⟩, step323042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150232 : Forces 13 101 11 [1,6,0,8,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229238⟩, True.intro⟩, step229239⟩, True.intro⟩, True.intro⟩, step229240⟩, True.intro⟩, step229241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150233 : Forces 13 101 11 [1,6,0,8,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88029 : Forces 13 101 10 [1,6,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150229⟩, True.intro⟩, step150230⟩, True.intro⟩, True.intro⟩, step150231⟩, step150232⟩, step150233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150234 : Forces 13 101 11 [1,6,0,8,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229242 : Forces 13 101 12 [1,6,10,8,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229243 : Forces 13 101 12 [1,6,10,8,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step229244 : Forces 13 101 12 [1,6,10,8,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step323043 : Forces 13 101 13 [1,6,10,8,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323044 : Forces 13 101 13 [1,6,10,8,12,4,0,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323045 : Forces 13 101 13 [1,6,10,8,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step323046 : Forces 13 101 13 [1,6,10,8,0,4,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229245 : Forces 13 101 12 [1,6,10,8,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step323043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323044⟩, True.intro⟩, step323045⟩, True.intro⟩, True.intro⟩, step323046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229246 : Forces 13 101 12 [1,6,10,8,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150235 : Forces 13 101 11 [1,6,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229243⟩, True.intro⟩, step229244⟩, True.intro⟩, step229245⟩, step229246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229247 : Forces 13 101 12 [1,6,0,8,10,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step229248 : Forces 13 101 12 [1,6,11,8,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step323047 : Forces 13 101 13 [1,6,0,8,10,4,11,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323048 : Forces 13 101 13 [1,6,12,8,10,4,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step390244 : Forces 13 101 14 [1,6,0,8,10,4,11,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390245 : Forces 13 101 14 [1,6,13,8,10,4,11,9,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step390246 : Forces 13 101 14 [1,6,0,8,10,4,11,9,12,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323049 : Forces 13 101 13 [1,6,0,8,10,4,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step390244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323050 : Forces 13 101 13 [1,6,0,8,10,4,11,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229249 : Forces 13 101 12 [1,6,0,8,10,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step323047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323049⟩, step323050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323051 : Forces 13 101 13 [1,6,0,8,10,4,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323052 : Forces 13 101 13 [1,6,12,8,10,4,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step390247 : Forces 13 101 14 [1,6,0,8,10,4,12,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390248 : Forces 13 101 14 [1,6,13,8,10,4,12,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390249 : Forces 13 101 14 [1,6,0,8,10,4,12,9,11,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323053 : Forces 13 101 13 [1,6,0,8,10,4,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390250 : Forces 13 101 14 [1,6,0,8,10,4,0,9,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step390251 : Forces 13 101 14 [1,6,13,8,10,4,0,9,11,12,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step390252 : Forces 13 101 14 [1,6,0,8,10,4,13,9,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step323054 : Forces 13 101 13 [1,6,0,8,10,4,0,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step390250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229250 : Forces 13 101 12 [1,6,0,8,10,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step323051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323053⟩, True.intro⟩, True.intro⟩, step323054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229251 : Forces 13 101 12 [1,6,0,8,10,4,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150236 : Forces 13 101 11 [1,6,0,8,10,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229249⟩, True.intro⟩, step229250⟩, step229251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229252 : Forces 13 101 12 [1,6,0,8,0,4,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229253 : Forces 13 101 12 [1,6,11,8,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step229254 : Forces 13 101 12 [1,6,0,8,11,4,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step323055 : Forces 13 101 13 [1,6,0,8,0,4,10,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323056 : Forces 13 101 13 [1,6,12,8,0,4,10,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323057 : Forces 13 101 13 [1,6,0,8,12,4,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323058 : Forces 13 101 13 [1,6,0,8,0,4,10,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step229255 : Forces 13 101 12 [1,6,0,8,0,4,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step323055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323056⟩, True.intro⟩, step323057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229256 : Forces 13 101 12 [1,6,0,8,0,4,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150237 : Forces 13 101 11 [1,6,0,8,0,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229253⟩, True.intro⟩, step229254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229255⟩, step229256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229257 : Forces 13 101 12 [1,6,0,8,0,4,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229258 : Forces 13 101 12 [1,6,11,8,0,4,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229259 : Forces 13 101 12 [1,6,0,8,11,4,0,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step323059 : Forces 13 101 13 [1,6,0,8,0,4,11,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323060 : Forces 13 101 13 [1,6,12,8,0,4,11,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step323061 : Forces 13 101 13 [1,6,0,8,12,4,11,9,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step323062 : Forces 13 101 13 [1,6,0,8,0,4,11,9,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229260 : Forces 13 101 12 [1,6,0,8,0,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step323059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323060⟩, True.intro⟩, step323061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323063 : Forces 13 101 13 [1,6,0,8,0,4,0,9,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323064 : Forces 13 101 13 [1,6,12,8,0,4,0,9,10,11,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step323065 : Forces 13 101 13 [1,6,0,8,12,4,0,9,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323066 : Forces 13 101 13 [1,6,0,8,0,4,12,9,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229261 : Forces 13 101 12 [1,6,0,8,0,4,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step323063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323064⟩, True.intro⟩, step323065⟩, True.intro⟩, step323066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150238 : Forces 13 101 11 [1,6,0,8,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step229257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229258⟩, True.intro⟩, step229259⟩, True.intro⟩, step229260⟩, True.intro⟩, True.intro⟩, step229261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229262 : Forces 13 101 12 [1,6,0,8,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323067 : Forces 13 101 13 [1,6,11,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step323068 : Forces 13 101 13 [1,6,11,8,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step323069 : Forces 13 101 13 [1,6,11,8,0,4,12,9,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step323070 : Forces 13 101 13 [1,6,11,8,0,4,0,9,12,10,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step229263 : Forces 13 101 12 [1,6,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step323067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323068⟩, True.intro⟩, step323069⟩, True.intro⟩, step323070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229264 : Forces 13 101 12 [1,6,0,8,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step229265 : Forces 13 101 12 [1,6,0,8,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step323071 : Forces 13 101 13 [1,6,0,8,0,4,0,9,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323072 : Forces 13 101 13 [1,6,12,8,0,4,0,9,11,10,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step323073 : Forces 13 101 13 [1,6,0,8,12,4,0,9,11,10,3,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step323074 : Forces 13 101 13 [1,6,0,8,0,4,12,9,11,10,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step229266 : Forces 13 101 12 [1,6,0,8,0,4,0,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step323071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323072⟩, True.intro⟩, step323073⟩, True.intro⟩, step323074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150239 : Forces 13 101 11 [1,6,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step229262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229263⟩, True.intro⟩, step229264⟩, True.intro⟩, step229265⟩, True.intro⟩, step229266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88030 : Forces 13 101 10 [1,6,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150235⟩, True.intro⟩, step150236⟩, True.intro⟩, step150237⟩, True.intro⟩, step150238⟩, step150239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150240 : Forces 13 101 11 [1,6,0,8,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229267 : Forces 13 101 12 [1,6,10,8,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229268 : Forces 13 101 12 [1,6,10,8,11,4,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step323075 : Forces 13 101 13 [1,6,10,8,0,4,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323076 : Forces 13 101 13 [1,6,10,8,12,4,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step390253 : Forces 13 101 14 [1,6,10,8,0,4,11,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step390254 : Forces 13 101 14 [1,6,10,8,13,4,11,12,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step390255 : Forces 13 101 14 [1,6,10,8,0,4,11,12,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step323077 : Forces 13 101 13 [1,6,10,8,0,4,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step390253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323078 : Forces 13 101 13 [1,6,10,8,0,4,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229269 : Forces 13 101 12 [1,6,10,8,0,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323076⟩, True.intro⟩, True.intro⟩, step323077⟩, True.intro⟩, step323078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323079 : Forces 13 101 13 [1,6,10,8,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323080 : Forces 13 101 13 [1,6,10,8,12,4,0,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323081 : Forces 13 101 13 [1,6,10,8,0,4,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323082 : Forces 13 101 13 [1,6,10,8,0,4,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229270 : Forces 13 101 12 [1,6,10,8,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step323079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323080⟩, True.intro⟩, step323081⟩, True.intro⟩, True.intro⟩, step323082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229271 : Forces 13 101 12 [1,6,10,8,0,4,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150241 : Forces 13 101 11 [1,6,10,8,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229268⟩, True.intro⟩, step229269⟩, step229270⟩, True.intro⟩, step229271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229272 : Forces 13 101 12 [1,6,0,8,10,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step229273 : Forces 13 101 12 [1,6,11,8,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step323083 : Forces 13 101 13 [1,6,0,8,10,4,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323084 : Forces 13 101 13 [1,6,12,8,10,4,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step390256 : Forces 13 101 14 [1,6,0,8,10,4,11,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390257 : Forces 13 101 14 [1,6,13,8,10,4,11,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step390258 : Forces 13 101 14 [1,6,0,8,10,4,11,12,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323085 : Forces 13 101 13 [1,6,0,8,10,4,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step390256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323086 : Forces 13 101 13 [1,6,0,8,10,4,11,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229274 : Forces 13 101 12 [1,6,0,8,10,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323085⟩, True.intro⟩, step323086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323087 : Forces 13 101 13 [1,6,0,8,10,4,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323088 : Forces 13 101 13 [1,6,12,8,10,4,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step390259 : Forces 13 101 14 [1,6,0,8,10,4,12,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390260 : Forces 13 101 14 [1,6,13,8,10,4,12,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390261 : Forces 13 101 14 [1,6,0,8,10,4,12,11,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323089 : Forces 13 101 13 [1,6,0,8,10,4,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390262 : Forces 13 101 14 [1,6,0,8,10,4,0,11,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step390263 : Forces 13 101 14 [1,6,13,8,10,4,0,11,9,12,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step390264 : Forces 13 101 14 [1,6,0,8,10,4,13,11,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step323090 : Forces 13 101 13 [1,6,0,8,10,4,0,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step390262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229275 : Forces 13 101 12 [1,6,0,8,10,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step323087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323089⟩, True.intro⟩, True.intro⟩, step323090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229276 : Forces 13 101 12 [1,6,0,8,10,4,0,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150242 : Forces 13 101 11 [1,6,0,8,10,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229274⟩, step229275⟩, True.intro⟩, step229276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229277 : Forces 13 101 12 [1,6,0,8,0,4,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step323091 : Forces 13 101 13 [1,6,11,8,0,4,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323092 : Forces 13 101 13 [1,6,11,8,12,4,10,0,9,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step323093 : Forces 13 101 13 [1,6,11,8,0,4,10,12,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step323094 : Forces 13 101 13 [1,6,11,8,0,4,10,0,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229278 : Forces 13 101 12 [1,6,11,8,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323092⟩, True.intro⟩, True.intro⟩, step323093⟩, True.intro⟩, step323094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323095 : Forces 13 101 13 [1,6,0,8,11,4,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323096 : Forces 13 101 13 [1,6,12,8,11,4,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step390265 : Forces 13 101 14 [1,6,0,8,11,4,10,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390266 : Forces 13 101 14 [1,6,13,8,11,4,10,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step390267 : Forces 13 101 14 [1,6,0,8,11,4,10,12,9,13,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step323097 : Forces 13 101 13 [1,6,0,8,11,4,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step390265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323098 : Forces 13 101 13 [1,6,0,8,11,4,10,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229279 : Forces 13 101 12 [1,6,0,8,11,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323097⟩, True.intro⟩, step323098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323099 : Forces 13 101 13 [1,6,0,8,0,4,10,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323100 : Forces 13 101 13 [1,6,12,8,0,4,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323101 : Forces 13 101 13 [1,6,0,8,12,4,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323102 : Forces 13 101 13 [1,6,0,8,0,4,10,11,9,12,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step229280 : Forces 13 101 12 [1,6,0,8,0,4,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step323099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323100⟩, True.intro⟩, step323101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229281 : Forces 13 101 12 [1,6,0,8,0,4,10,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150243 : Forces 13 101 11 [1,6,0,8,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229278⟩, True.intro⟩, step229279⟩, True.intro⟩, True.intro⟩, step229280⟩, True.intro⟩, step229281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229282 : Forces 13 101 12 [1,6,0,8,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229283 : Forces 13 101 12 [1,6,11,8,0,4,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229284 : Forces 13 101 12 [1,6,0,8,11,4,0,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step323103 : Forces 13 101 13 [1,6,0,8,0,4,11,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323104 : Forces 13 101 13 [1,6,12,8,0,4,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step390268 : Forces 13 101 14 [1,6,0,8,12,4,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390269 : Forces 13 101 14 [1,6,13,8,12,4,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390270 : Forces 13 101 14 [1,6,0,8,12,4,11,10,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step323105 : Forces 13 101 13 [1,6,0,8,12,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step390268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323106 : Forces 13 101 13 [1,6,0,8,0,4,11,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229285 : Forces 13 101 12 [1,6,0,8,0,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step323103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323104⟩, True.intro⟩, step323105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323107 : Forces 13 101 13 [1,6,0,8,0,4,0,10,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323108 : Forces 13 101 13 [1,6,12,8,0,4,0,10,9,11,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step323109 : Forces 13 101 13 [1,6,0,8,12,4,0,10,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323110 : Forces 13 101 13 [1,6,0,8,0,4,12,10,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229286 : Forces 13 101 12 [1,6,0,8,0,4,0,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step323107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323108⟩, True.intro⟩, step323109⟩, True.intro⟩, step323110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150244 : Forces 13 101 11 [1,6,0,8,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step229282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229283⟩, True.intro⟩, step229284⟩, True.intro⟩, step229285⟩, True.intro⟩, True.intro⟩, step229286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229287 : Forces 13 101 12 [1,6,0,8,0,4,0,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229288 : Forces 13 101 12 [1,6,11,8,0,4,0,0,9,10,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step229289 : Forces 13 101 12 [1,6,0,8,11,4,0,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step229290 : Forces 13 101 12 [1,6,0,8,0,4,11,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step323111 : Forces 13 101 13 [1,6,0,8,0,4,0,11,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323112 : Forces 13 101 13 [1,6,12,8,0,4,0,11,9,10,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step323113 : Forces 13 101 13 [1,6,0,8,12,4,0,11,9,10,3,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step426063 : Forces 13 101 15 [1,6,0,8,0,4,12,11,9,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426064 : Forces 13 101 15 [1,6,14,8,0,4,12,11,9,10,3,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step426065 : Forces 13 101 15 [1,6,0,8,14,4,12,11,9,10,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step390271 : Forces 13 101 14 [1,6,0,8,0,4,12,11,9,10,3,2] [] Required := by
  refine splitGap ?_ step426063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426064⟩, True.intro⟩, step426065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323114 : Forces 13 101 13 [1,6,0,8,0,4,12,11,9,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390271
  decide +kernel

theorem step229291 : Forces 13 101 12 [1,6,0,8,0,4,0,11,9,10,3,2] [] Required := by
  refine splitGap ?_ step323111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323112⟩, True.intro⟩, step323113⟩, True.intro⟩, step323114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150245 : Forces 13 101 11 [1,6,0,8,0,4,0,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step229287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229288⟩, True.intro⟩, step229289⟩, True.intro⟩, step229290⟩, step229291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88031 : Forces 13 101 10 [1,6,0,8,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150241⟩, True.intro⟩, step150242⟩, True.intro⟩, step150243⟩, step150244⟩, True.intro⟩, step150245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150246 : Forces 13 101 11 [1,6,0,8,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step150247 : Forces 13 101 11 [1,6,10,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e61a3148),(1666,p 0x4d13c7398314a)] ?_
  decide +kernel

theorem step150248 : Forces 13 101 11 [1,6,0,8,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150249 : Forces 13 101 11 [1,6,0,8,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step229292 : Forces 13 101 12 [1,6,0,8,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229293 : Forces 13 101 12 [1,6,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xc92941120e61a3148),(1666,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step390272 : Forces 13 101 14 [1,6,0,8,11,4,0,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step390273 : Forces 13 101 14 [1,6,13,8,11,4,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step390274 : Forces 13 101 14 [1,6,0,8,11,4,13,10,0,9,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step390275 : Forces 13 101 14 [1,6,0,8,11,4,0,10,13,9,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step323115 : Forces 13 101 13 [1,6,0,8,11,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step390272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390274⟩, True.intro⟩, step390275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229294 : Forces 13 101 12 [1,6,0,8,11,4,0,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323115
  decide +kernel

theorem step390276 : Forces 13 101 14 [1,6,0,8,0,4,11,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step390277 : Forces 13 101 14 [1,6,13,8,0,4,11,10,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step390278 : Forces 13 101 14 [1,6,0,8,13,4,11,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step390279 : Forces 13 101 14 [1,6,0,8,0,4,11,10,13,9,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step323116 : Forces 13 101 13 [1,6,0,8,0,4,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step390276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390277⟩, True.intro⟩, step390278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229295 : Forces 13 101 12 [1,6,0,8,0,4,11,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323116
  decide +kernel

theorem step390280 : Forces 13 101 14 [1,6,0,8,0,4,0,10,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step390281 : Forces 13 101 14 [1,6,13,8,0,4,0,10,11,9,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step390282 : Forces 13 101 14 [1,6,0,8,13,4,0,10,11,9,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step390283 : Forces 13 101 14 [1,6,0,8,0,4,13,10,11,9,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step323117 : Forces 13 101 13 [1,6,0,8,0,4,0,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step390280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390281⟩, True.intro⟩, step390282⟩, True.intro⟩, step390283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229296 : Forces 13 101 12 [1,6,0,8,0,4,0,10,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323117
  decide +kernel

theorem step150250 : Forces 13 101 11 [1,6,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step229292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229293⟩, True.intro⟩, step229294⟩, True.intro⟩, step229295⟩, True.intro⟩, step229296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229297 : Forces 13 101 12 [1,6,0,8,0,4,0,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229298 : Forces 13 101 12 [1,6,11,8,0,4,0,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step229299 : Forces 13 101 12 [1,6,0,8,11,4,0,0,10,9,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step390284 : Forces 13 101 14 [1,6,0,8,0,4,11,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step390285 : Forces 13 101 14 [1,6,13,8,0,4,11,0,10,9,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step390286 : Forces 13 101 14 [1,6,0,8,13,4,11,0,10,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step390287 : Forces 13 101 14 [1,6,0,8,0,4,11,13,10,9,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step323118 : Forces 13 101 13 [1,6,0,8,0,4,11,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step390284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390285⟩, True.intro⟩, step390286⟩, True.intro⟩, True.intro⟩, step390287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229300 : Forces 13 101 12 [1,6,0,8,0,4,11,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323118
  decide +kernel

theorem step390288 : Forces 13 101 14 [1,6,0,8,0,4,0,11,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step390289 : Forces 13 101 14 [1,6,13,8,0,4,0,11,10,9,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step390290 : Forces 13 101 14 [1,6,0,8,13,4,0,11,10,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step390291 : Forces 13 101 14 [1,6,0,8,0,4,13,11,10,9,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step323119 : Forces 13 101 13 [1,6,0,8,0,4,0,11,10,9,3,2] [] Required := by
  refine splitGap ?_ step390288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390289⟩, True.intro⟩, step390290⟩, True.intro⟩, step390291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229301 : Forces 13 101 12 [1,6,0,8,0,4,0,11,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323119
  decide +kernel

theorem step150251 : Forces 13 101 11 [1,6,0,8,0,4,0,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step229297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229298⟩, True.intro⟩, step229299⟩, True.intro⟩, step229300⟩, step229301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88032 : Forces 13 101 10 [1,6,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step150246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150247⟩, True.intro⟩, step150248⟩, True.intro⟩, step150249⟩, step150250⟩, step150251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42535 : Forces 13 101 9 [1,6,0,8,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88027⟩, True.intro⟩, step88028⟩, True.intro⟩, step88029⟩, step88030⟩, step88031⟩, step88032⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
