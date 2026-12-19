import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16858 : Forces 13 101 8 [1,0,0,5,0,3,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step78959 : Forces 13 101 10 [1,7,0,5,0,3,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78960 : Forces 13 101 10 [1,7,9,5,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6554d120e61a3148)] ?_
  decide +kernel

theorem step139261 : Forces 13 101 11 [1,7,0,5,9,3,0,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step139262 : Forces 13 101 11 [1,7,10,5,9,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 6 17 ?_
  decide +kernel

theorem step139263 : Forces 13 101 11 [1,7,0,5,9,3,10,0,0,0,4,2] [] Required := by
  refine priced 10001 [(526,p 0x19655250712830841442083c618830c2),(527,p 0x6594c941c420c24418820c2),(2631,p 0xaa64210)] ?_
  decide +kernel

theorem step139264 : Forces 13 101 11 [1,7,0,5,9,3,0,10,0,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(417,p 0x1925291e39cc),(833,p 0x5494a439ce),(417,p 0x2a4a52)] ?_
  decide +kernel

theorem step216246 : Forces 13 101 12 [1,7,0,5,9,3,0,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step216247 : Forces 13 101 12 [1,7,11,5,9,3,0,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step216248 : Forces 13 101 12 [1,7,0,5,9,3,11,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step380969 : Forces 13 101 14 [1,7,0,5,9,3,0,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380970 : Forces 13 101 14 [1,7,13,5,9,3,0,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step380971 : Forces 13 101 14 [1,7,0,5,9,3,13,11,10,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step380972 : Forces 13 101 14 [1,7,0,5,9,3,0,11,10,13,4,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step308990 : Forces 13 101 13 [1,7,0,5,9,3,0,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step380969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380971⟩, True.intro⟩, True.intro⟩, step380972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216249 : Forces 13 101 12 [1,7,0,5,9,3,0,11,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step308990
  decide +kernel

theorem step216250 : Forces 13 101 12 [1,7,0,5,9,3,0,0,10,11,4,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step139265 : Forces 13 101 11 [1,7,0,5,9,3,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step216246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216248⟩, step216249⟩, True.intro⟩, step216250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139266 : Forces 13 101 11 [1,7,0,5,9,3,0,0,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step78961 : Forces 13 101 10 [1,7,0,5,9,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step139261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139263⟩, step139264⟩, step139265⟩, step139266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139267 : Forces 13 101 11 [1,7,0,5,0,3,9,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step139268 : Forces 13 101 11 [1,7,10,5,0,3,9,0,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061a3148)] ?_
  decide +kernel

theorem step139269 : Forces 13 101 11 [1,7,0,5,10,3,9,0,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a34418820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step216251 : Forces 13 101 12 [1,7,0,5,0,3,9,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step216252 : Forces 13 101 12 [1,7,11,5,0,3,9,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step216253 : Forces 13 101 12 [1,7,0,5,11,3,9,10,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step380973 : Forces 13 101 14 [1,7,0,5,0,3,9,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380974 : Forces 13 101 14 [1,7,13,5,0,3,9,10,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step380975 : Forces 13 101 14 [1,7,0,5,13,3,9,10,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step380976 : Forces 13 101 14 [1,7,0,5,0,3,9,10,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step308991 : Forces 13 101 13 [1,7,0,5,0,3,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step380973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380974⟩, True.intro⟩, step380975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216254 : Forces 13 101 12 [1,7,0,5,0,3,9,10,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step308991
  decide +kernel

theorem step380977 : Forces 13 101 14 [1,7,0,5,0,3,9,10,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420474 : Forces 13 101 15 [1,7,13,5,0,3,9,10,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step420475 : Forces 13 101 15 [1,7,13,5,14,3,9,10,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step420476 : Forces 13 101 15 [1,7,13,5,0,3,9,10,14,11,4,2] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step380978 : Forces 13 101 14 [1,7,13,5,0,3,9,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step420474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420477 : Forces 13 101 15 [1,7,0,5,13,3,9,10,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420478 : Forces 13 101 15 [1,7,14,5,13,3,9,10,0,11,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step420479 : Forces 13 101 15 [1,7,0,5,13,3,9,10,14,11,4,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step380979 : Forces 13 101 14 [1,7,0,5,13,3,9,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step420477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420480 : Forces 13 101 15 [1,7,0,5,0,3,9,10,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420481 : Forces 13 101 15 [1,7,14,5,0,3,9,10,13,11,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step420482 : Forces 13 101 15 [1,7,0,5,14,3,9,10,13,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step380980 : Forces 13 101 14 [1,7,0,5,0,3,9,10,13,11,4,2] [] Required := by
  refine splitGap ?_ step420480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420481⟩, True.intro⟩, step420482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308992 : Forces 13 101 13 [1,7,0,5,0,3,9,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step380977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380978⟩, True.intro⟩, step380979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216255 : Forces 13 101 12 [1,7,0,5,0,3,9,10,0,11,4,2] [] Required := by
  refine advance 5 7 ?_ step308992
  decide +kernel

theorem step139270 : Forces 13 101 11 [1,7,0,5,0,3,9,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step216251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216252⟩, True.intro⟩, step216253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216254⟩, step216255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216256 : Forces 13 101 12 [1,7,0,5,0,3,9,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step380981 : Forces 13 101 14 [1,7,11,5,0,3,9,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380982 : Forces 13 101 14 [1,7,11,5,13,3,9,0,10,0,4,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step380983 : Forces 13 101 14 [1,7,11,5,0,3,9,13,10,0,4,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step380984 : Forces 13 101 14 [1,7,11,5,0,3,9,0,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step308993 : Forces 13 101 13 [1,7,11,5,0,3,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step380981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380982⟩, True.intro⟩, True.intro⟩, step380983⟩, True.intro⟩, step380984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216257 : Forces 13 101 12 [1,7,11,5,0,3,9,0,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step308993
  decide +kernel

theorem step380985 : Forces 13 101 14 [1,7,0,5,11,3,9,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380986 : Forces 13 101 14 [1,7,13,5,11,3,9,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step380987 : Forces 13 101 14 [1,7,0,5,11,3,9,13,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380988 : Forces 13 101 14 [1,7,0,5,11,3,9,0,10,13,4,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308994 : Forces 13 101 13 [1,7,0,5,11,3,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step380985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380987⟩, True.intro⟩, step380988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216258 : Forces 13 101 12 [1,7,0,5,11,3,9,0,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step308994
  decide +kernel

theorem step380989 : Forces 13 101 14 [1,7,0,5,0,3,9,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380990 : Forces 13 101 14 [1,7,13,5,0,3,9,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step380991 : Forces 13 101 14 [1,7,0,5,13,3,9,11,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step380992 : Forces 13 101 14 [1,7,0,5,0,3,9,11,10,13,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step308995 : Forces 13 101 13 [1,7,0,5,0,3,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step380989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380990⟩, True.intro⟩, step380991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216259 : Forces 13 101 12 [1,7,0,5,0,3,9,11,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step308995
  decide +kernel

theorem step380993 : Forces 13 101 14 [1,7,0,5,0,3,9,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380994 : Forces 13 101 14 [1,7,13,5,0,3,9,0,10,11,4,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step380995 : Forces 13 101 14 [1,7,0,5,13,3,9,0,10,11,4,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step380996 : Forces 13 101 14 [1,7,0,5,0,3,9,13,10,11,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step308996 : Forces 13 101 13 [1,7,0,5,0,3,9,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step380993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380994⟩, True.intro⟩, step380995⟩, True.intro⟩, True.intro⟩, step380996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216260 : Forces 13 101 12 [1,7,0,5,0,3,9,0,10,11,4,2] [] Required := by
  refine advance 5 7 ?_ step308996
  decide +kernel

theorem step139271 : Forces 13 101 11 [1,7,0,5,0,3,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step216256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216257⟩, True.intro⟩, step216258⟩, True.intro⟩, True.intro⟩, step216259⟩, True.intro⟩, step216260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216261 : Forces 13 101 12 [1,7,0,5,0,3,9,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step216262 : Forces 13 101 12 [1,7,11,5,0,3,9,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step216263 : Forces 13 101 12 [1,7,0,5,11,3,9,0,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step380997 : Forces 13 101 14 [1,7,0,5,0,3,9,11,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380998 : Forces 13 101 14 [1,7,13,5,0,3,9,11,0,10,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step380999 : Forces 13 101 14 [1,7,0,5,13,3,9,11,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step381000 : Forces 13 101 14 [1,7,0,5,0,3,9,11,13,10,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step308997 : Forces 13 101 13 [1,7,0,5,0,3,9,11,0,10,4,2] [] Required := by
  refine splitGap ?_ step380997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380998⟩, True.intro⟩, step380999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216264 : Forces 13 101 12 [1,7,0,5,0,3,9,11,0,10,4,2] [] Required := by
  refine advance 5 7 ?_ step308997
  decide +kernel

theorem step381001 : Forces 13 101 14 [1,7,0,5,0,3,9,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381002 : Forces 13 101 14 [1,7,13,5,0,3,9,0,11,10,4,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step381003 : Forces 13 101 14 [1,7,0,5,13,3,9,0,11,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step381004 : Forces 13 101 14 [1,7,0,5,0,3,9,13,11,10,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step308998 : Forces 13 101 13 [1,7,0,5,0,3,9,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step381001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381002⟩, True.intro⟩, step381003⟩, True.intro⟩, True.intro⟩, step381004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216265 : Forces 13 101 12 [1,7,0,5,0,3,9,0,11,10,4,2] [] Required := by
  refine advance 5 7 ?_ step308998
  decide +kernel

theorem step139272 : Forces 13 101 11 [1,7,0,5,0,3,9,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step216261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216262⟩, True.intro⟩, step216263⟩, True.intro⟩, True.intro⟩, step216264⟩, step216265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78962 : Forces 13 101 10 [1,7,0,5,0,3,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step139267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139268⟩, True.intro⟩, step139269⟩, True.intro⟩, True.intro⟩, step139270⟩, step139271⟩, step139272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139273 : Forces 13 101 11 [1,7,0,5,0,3,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139274 : Forces 13 101 11 [1,7,10,5,0,3,0,9,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step216266 : Forces 13 101 12 [1,7,0,5,10,3,0,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step216267 : Forces 13 101 12 [1,7,11,5,10,3,0,9,0,0,4,2] [] Required := by
  refine collision 1 3 3 6 18 ?_
  decide +kernel

theorem step308999 : Forces 13 101 13 [1,7,0,5,10,3,11,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step309000 : Forces 13 101 13 [1,7,12,5,10,3,11,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step309001 : Forces 13 101 13 [1,7,0,5,10,3,11,9,12,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step309002 : Forces 13 101 13 [1,7,0,5,10,3,11,9,0,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step216268 : Forces 13 101 12 [1,7,0,5,10,3,11,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step308999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309001⟩, step309002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309003 : Forces 13 101 13 [1,7,0,5,10,3,0,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309004 : Forces 13 101 13 [1,7,12,5,10,3,0,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step309005 : Forces 13 101 13 [1,7,0,5,10,3,12,9,11,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step309006 : Forces 13 101 13 [1,7,0,5,10,3,0,9,11,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step216269 : Forces 13 101 12 [1,7,0,5,10,3,0,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step309003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309005⟩, True.intro⟩, True.intro⟩, step309006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216270 : Forces 13 101 12 [1,7,0,5,10,3,0,9,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step139275 : Forces 13 101 11 [1,7,0,5,10,3,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step216266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216268⟩, True.intro⟩, step216269⟩, step216270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216271 : Forces 13 101 12 [1,7,0,5,0,3,10,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step216272 : Forces 13 101 12 [1,7,11,5,0,3,10,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step216273 : Forces 13 101 12 [1,7,0,5,11,3,10,9,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step309007 : Forces 13 101 13 [1,7,0,5,0,3,10,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309008 : Forces 13 101 13 [1,7,12,5,0,3,10,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step309009 : Forces 13 101 13 [1,7,0,5,12,3,10,9,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step420483 : Forces 13 101 15 [1,7,0,5,0,3,10,9,11,12,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420484 : Forces 13 101 15 [1,7,14,5,0,3,10,9,11,12,4,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step420485 : Forces 13 101 15 [1,7,0,5,14,3,10,9,11,12,4,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step381005 : Forces 13 101 14 [1,7,0,5,0,3,10,9,11,12,4,2] [] Required := by
  refine splitGap ?_ step420483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420484⟩, True.intro⟩, step420485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309010 : Forces 13 101 13 [1,7,0,5,0,3,10,9,11,12,4,2] [] Required := by
  refine advance 5 7 ?_ step381005
  decide +kernel

theorem step216274 : Forces 13 101 12 [1,7,0,5,0,3,10,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step309007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309008⟩, True.intro⟩, step309009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309011 : Forces 13 101 13 [1,7,0,5,0,3,10,9,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step309012 : Forces 13 101 13 [1,7,12,5,0,3,10,9,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step309013 : Forces 13 101 13 [1,7,0,5,12,3,10,9,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step420486 : Forces 13 101 15 [1,7,0,5,0,3,10,9,12,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420487 : Forces 13 101 15 [1,7,14,5,0,3,10,9,12,11,4,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step420488 : Forces 13 101 15 [1,7,0,5,14,3,10,9,12,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step381006 : Forces 13 101 14 [1,7,0,5,0,3,10,9,12,11,4,2] [] Required := by
  refine splitGap ?_ step420486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420487⟩, True.intro⟩, step420488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309014 : Forces 13 101 13 [1,7,0,5,0,3,10,9,12,11,4,2] [] Required := by
  refine advance 5 7 ?_ step381006
  decide +kernel

theorem step216275 : Forces 13 101 12 [1,7,0,5,0,3,10,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step309011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309012⟩, True.intro⟩, step309013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139276 : Forces 13 101 11 [1,7,0,5,0,3,10,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step216271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216272⟩, True.intro⟩, step216273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216274⟩, step216275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216276 : Forces 13 101 12 [1,7,0,5,0,3,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216277 : Forces 13 101 12 [1,7,11,5,0,3,0,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step216278 : Forces 13 101 12 [1,7,0,5,11,3,0,9,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step309015 : Forces 13 101 13 [1,7,0,5,0,3,11,9,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309016 : Forces 13 101 13 [1,7,12,5,0,3,11,9,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step309017 : Forces 13 101 13 [1,7,0,5,12,3,11,9,10,0,4,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step309018 : Forces 13 101 13 [1,7,0,5,0,3,11,9,10,12,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step216279 : Forces 13 101 12 [1,7,0,5,0,3,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step309015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309016⟩, True.intro⟩, step309017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309019 : Forces 13 101 13 [1,7,0,5,0,3,0,9,10,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309020 : Forces 13 101 13 [1,7,12,5,0,3,0,9,10,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step309021 : Forces 13 101 13 [1,7,0,5,12,3,0,9,10,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step309022 : Forces 13 101 13 [1,7,0,5,0,3,12,9,10,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step216280 : Forces 13 101 12 [1,7,0,5,0,3,0,9,10,11,4,2] [] Required := by
  refine splitGap ?_ step309019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309020⟩, True.intro⟩, step309021⟩, True.intro⟩, step309022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139277 : Forces 13 101 11 [1,7,0,5,0,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step216276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216277⟩, True.intro⟩, step216278⟩, True.intro⟩, step216279⟩, True.intro⟩, True.intro⟩, step216280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216281 : Forces 13 101 12 [1,7,0,5,0,3,0,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216282 : Forces 13 101 12 [1,7,11,5,0,3,0,9,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step216283 : Forces 13 101 12 [1,7,0,5,11,3,0,9,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step216284 : Forces 13 101 12 [1,7,0,5,0,3,11,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step309023 : Forces 13 101 13 [1,7,0,5,0,3,0,9,11,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309024 : Forces 13 101 13 [1,7,12,5,0,3,0,9,11,10,4,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step309025 : Forces 13 101 13 [1,7,0,5,12,3,0,9,11,10,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step309026 : Forces 13 101 13 [1,7,0,5,0,3,12,9,11,10,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step216285 : Forces 13 101 12 [1,7,0,5,0,3,0,9,11,10,4,2] [] Required := by
  refine splitGap ?_ step309023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309024⟩, True.intro⟩, step309025⟩, True.intro⟩, step309026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139278 : Forces 13 101 11 [1,7,0,5,0,3,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step216281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216282⟩, True.intro⟩, step216283⟩, True.intro⟩, step216284⟩, True.intro⟩, step216285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78963 : Forces 13 101 10 [1,7,0,5,0,3,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step139273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139274⟩, True.intro⟩, step139275⟩, True.intro⟩, step139276⟩, True.intro⟩, step139277⟩, step139278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139279 : Forces 13 101 11 [1,7,0,5,0,3,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216286 : Forces 13 101 12 [1,7,10,5,0,3,0,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216287 : Forces 13 101 12 [1,7,10,5,11,3,0,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step309027 : Forces 13 101 13 [1,7,10,5,0,3,11,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309028 : Forces 13 101 13 [1,7,10,5,12,3,11,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step309029 : Forces 13 101 13 [1,7,10,5,0,3,11,12,9,0,4,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step309030 : Forces 13 101 13 [1,7,10,5,0,3,11,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216288 : Forces 13 101 12 [1,7,10,5,0,3,11,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step309027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309028⟩, True.intro⟩, True.intro⟩, step309029⟩, True.intro⟩, step309030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309031 : Forces 13 101 13 [1,7,10,5,0,3,0,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309032 : Forces 13 101 13 [1,7,10,5,12,3,0,11,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step309033 : Forces 13 101 13 [1,7,10,5,0,3,12,11,9,0,4,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step309034 : Forces 13 101 13 [1,7,10,5,0,3,0,11,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216289 : Forces 13 101 12 [1,7,10,5,0,3,0,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step309031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309032⟩, True.intro⟩, step309033⟩, True.intro⟩, True.intro⟩, step309034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216290 : Forces 13 101 12 [1,7,10,5,0,3,0,0,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139280 : Forces 13 101 11 [1,7,10,5,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step216286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216287⟩, True.intro⟩, step216288⟩, step216289⟩, True.intro⟩, step216290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216291 : Forces 13 101 12 [1,7,0,5,10,3,0,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step216292 : Forces 13 101 12 [1,7,11,5,10,3,0,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 6 18 ?_
  decide +kernel

theorem step309035 : Forces 13 101 13 [1,7,0,5,10,3,11,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309036 : Forces 13 101 13 [1,7,12,5,10,3,11,0,9,0,4,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step447240 : Forces 13 101 17 [1,7,0,5,10,3,11,12,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step447241 : Forces 13 101 17 [1,7,16,5,10,3,11,12,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step447242 : Forces 13 101 17 [1,7,0,5,10,3,11,12,9,16,4,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step439457 : Forces 13 101 16 [1,7,0,5,10,3,11,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step447240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420489 : Forces 13 101 15 [1,7,0,5,10,3,11,12,9,0,4,2] [] Required := by
  refine advance 3 5 ?_ step439457
  decide +kernel

theorem step381007 : Forces 13 101 14 [1,7,0,5,10,3,11,12,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420489
  decide +kernel

theorem step309037 : Forces 13 101 13 [1,7,0,5,10,3,11,12,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381007
  decide +kernel

theorem step309038 : Forces 13 101 13 [1,7,0,5,10,3,11,0,9,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step216293 : Forces 13 101 12 [1,7,0,5,10,3,11,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step309035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309037⟩, True.intro⟩, step309038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309039 : Forces 13 101 13 [1,7,0,5,10,3,0,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309040 : Forces 13 101 13 [1,7,12,5,10,3,0,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step309041 : Forces 13 101 13 [1,7,0,5,10,3,12,11,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step309042 : Forces 13 101 13 [1,7,0,5,10,3,0,11,9,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step216294 : Forces 13 101 12 [1,7,0,5,10,3,0,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step309039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309041⟩, True.intro⟩, True.intro⟩, step309042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216295 : Forces 13 101 12 [1,7,0,5,10,3,0,0,9,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step139281 : Forces 13 101 11 [1,7,0,5,10,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step216291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216293⟩, step216294⟩, True.intro⟩, step216295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216296 : Forces 13 101 12 [1,7,0,5,0,3,10,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step309043 : Forces 13 101 13 [1,7,11,5,0,3,10,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309044 : Forces 13 101 13 [1,7,11,5,12,3,10,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420490 : Forces 13 101 15 [1,7,11,5,0,3,10,12,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step420491 : Forces 13 101 15 [1,7,11,5,14,3,10,12,9,0,4,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step420492 : Forces 13 101 15 [1,7,11,5,0,3,10,12,9,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381008 : Forces 13 101 14 [1,7,11,5,0,3,10,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step420490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309045 : Forces 13 101 13 [1,7,11,5,0,3,10,12,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381008
  decide +kernel

theorem step309046 : Forces 13 101 13 [1,7,11,5,0,3,10,0,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216297 : Forces 13 101 12 [1,7,11,5,0,3,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step309043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309044⟩, True.intro⟩, True.intro⟩, step309045⟩, True.intro⟩, step309046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309047 : Forces 13 101 13 [1,7,0,5,11,3,10,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309048 : Forces 13 101 13 [1,7,12,5,11,3,10,0,9,0,4,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step439458 : Forces 13 101 16 [1,7,0,5,11,3,10,12,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439459 : Forces 13 101 16 [1,7,15,5,11,3,10,12,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step439460 : Forces 13 101 16 [1,7,0,5,11,3,10,12,9,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step420493 : Forces 13 101 15 [1,7,0,5,11,3,10,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step439458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381009 : Forces 13 101 14 [1,7,0,5,11,3,10,12,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420493
  decide +kernel

theorem step309049 : Forces 13 101 13 [1,7,0,5,11,3,10,12,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381009
  decide +kernel

theorem step309050 : Forces 13 101 13 [1,7,0,5,11,3,10,0,9,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step216298 : Forces 13 101 12 [1,7,0,5,11,3,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step309047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309049⟩, True.intro⟩, step309050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309051 : Forces 13 101 13 [1,7,0,5,0,3,10,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309052 : Forces 13 101 13 [1,7,12,5,0,3,10,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step309053 : Forces 13 101 13 [1,7,0,5,12,3,10,11,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step309054 : Forces 13 101 13 [1,7,0,5,0,3,10,11,9,12,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step216299 : Forces 13 101 12 [1,7,0,5,0,3,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step309051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309052⟩, True.intro⟩, step309053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309055 : Forces 13 101 13 [1,7,0,5,0,3,10,0,9,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step309056 : Forces 13 101 13 [1,7,12,5,0,3,10,0,9,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step309057 : Forces 13 101 13 [1,7,0,5,12,3,10,0,9,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step309058 : Forces 13 101 13 [1,7,0,5,0,3,10,12,9,11,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step216300 : Forces 13 101 12 [1,7,0,5,0,3,10,0,9,11,4,2] [] Required := by
  refine splitGap ?_ step309055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309056⟩, True.intro⟩, step309057⟩, True.intro⟩, True.intro⟩, step309058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139282 : Forces 13 101 11 [1,7,0,5,0,3,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step216296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216297⟩, True.intro⟩, step216298⟩, True.intro⟩, True.intro⟩, step216299⟩, True.intro⟩, step216300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216301 : Forces 13 101 12 [1,7,0,5,0,3,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216302 : Forces 13 101 12 [1,7,11,5,0,3,0,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step216303 : Forces 13 101 12 [1,7,0,5,11,3,0,10,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step309059 : Forces 13 101 13 [1,7,0,5,0,3,11,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309060 : Forces 13 101 13 [1,7,12,5,0,3,11,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step381010 : Forces 13 101 14 [1,7,0,5,12,3,11,10,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step381011 : Forces 13 101 14 [1,7,13,5,12,3,11,10,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step381012 : Forces 13 101 14 [1,7,0,5,12,3,11,10,9,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step309061 : Forces 13 101 13 [1,7,0,5,12,3,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step381010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309062 : Forces 13 101 13 [1,7,0,5,0,3,11,10,9,12,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step216304 : Forces 13 101 12 [1,7,0,5,0,3,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step309059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309060⟩, True.intro⟩, step309061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309063 : Forces 13 101 13 [1,7,0,5,0,3,0,10,9,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309064 : Forces 13 101 13 [1,7,12,5,0,3,0,10,9,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step309065 : Forces 13 101 13 [1,7,0,5,12,3,0,10,9,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step309066 : Forces 13 101 13 [1,7,0,5,0,3,12,10,9,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step216305 : Forces 13 101 12 [1,7,0,5,0,3,0,10,9,11,4,2] [] Required := by
  refine splitGap ?_ step309063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309064⟩, True.intro⟩, step309065⟩, True.intro⟩, step309066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139283 : Forces 13 101 11 [1,7,0,5,0,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step216301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216302⟩, True.intro⟩, step216303⟩, True.intro⟩, step216304⟩, True.intro⟩, True.intro⟩, step216305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216306 : Forces 13 101 12 [1,7,0,5,0,3,0,0,9,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216307 : Forces 13 101 12 [1,7,11,5,0,3,0,0,9,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step216308 : Forces 13 101 12 [1,7,0,5,11,3,0,0,9,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step216309 : Forces 13 101 12 [1,7,0,5,0,3,11,0,9,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step309067 : Forces 13 101 13 [1,7,0,5,0,3,0,11,9,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309068 : Forces 13 101 13 [1,7,12,5,0,3,0,11,9,10,4,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step309069 : Forces 13 101 13 [1,7,0,5,12,3,0,11,9,10,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step309070 : Forces 13 101 13 [1,7,0,5,0,3,12,11,9,10,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step216310 : Forces 13 101 12 [1,7,0,5,0,3,0,11,9,10,4,2] [] Required := by
  refine splitGap ?_ step309067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309068⟩, True.intro⟩, step309069⟩, True.intro⟩, step309070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139284 : Forces 13 101 11 [1,7,0,5,0,3,0,0,9,10,4,2] [] Required := by
  refine splitGap ?_ step216306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216307⟩, True.intro⟩, step216308⟩, True.intro⟩, step216309⟩, step216310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78964 : Forces 13 101 10 [1,7,0,5,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step139279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139280⟩, True.intro⟩, step139281⟩, True.intro⟩, step139282⟩, step139283⟩, True.intro⟩, step139284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139285 : Forces 13 101 11 [1,7,0,5,0,3,0,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139286 : Forces 13 101 11 [1,7,10,5,0,3,0,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step139287 : Forces 13 101 11 [1,7,0,5,10,3,0,0,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step139288 : Forces 13 101 11 [1,7,0,5,0,3,10,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step216311 : Forces 13 101 12 [1,7,0,5,0,3,0,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216312 : Forces 13 101 12 [1,7,11,5,0,3,0,10,0,9,4,2] [] Required := by
  refine priced 10001 [(769,p 0xb94941120e61e3148),(769,p 0xb94941120e61a3148),(770,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step309071 : Forces 13 101 13 [1,7,0,5,11,3,0,10,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step309072 : Forces 13 101 13 [1,7,12,5,11,3,0,10,0,9,4,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step309073 : Forces 13 101 13 [1,7,0,5,11,3,12,10,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step450016 : Forces 13 101 18 [1,7,0,5,11,3,0,10,12,9,4,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450017 : Forces 13 101 18 [1,7,17,5,11,3,0,10,12,9,4,2] [] Required := by
  refine collision 0 3 8 11 25 ?_
  decide +kernel

theorem step450018 : Forces 13 101 18 [1,7,0,5,11,3,17,10,12,9,4,2] [] Required := by
  refine collision 6 8 8 12 27 ?_
  decide +kernel

theorem step447243 : Forces 13 101 17 [1,7,0,5,11,3,0,10,12,9,4,2] [] Required := by
  refine splitGap ?_ step450016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439461 : Forces 13 101 16 [1,7,0,5,11,3,0,10,12,9,4,2] [] Required := by
  refine advance 3 5 ?_ step447243
  decide +kernel

theorem step420494 : Forces 13 101 15 [1,7,0,5,11,3,0,10,12,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439461
  decide +kernel

theorem step381013 : Forces 13 101 14 [1,7,0,5,11,3,0,10,12,9,4,2] [] Required := by
  refine advance 4 6 ?_ step420494
  decide +kernel

theorem step309074 : Forces 13 101 13 [1,7,0,5,11,3,0,10,12,9,4,2] [] Required := by
  refine advance 9 11 ?_ step381013
  decide +kernel

theorem step216313 : Forces 13 101 12 [1,7,0,5,11,3,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step309071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309073⟩, True.intro⟩, step309074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309075 : Forces 13 101 13 [1,7,0,5,0,3,11,10,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step309076 : Forces 13 101 13 [1,7,12,5,0,3,11,10,0,9,4,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step309077 : Forces 13 101 13 [1,7,0,5,12,3,11,10,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309078 : Forces 13 101 13 [1,7,0,5,0,3,11,10,12,9,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step216314 : Forces 13 101 12 [1,7,0,5,0,3,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step309075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309076⟩, True.intro⟩, step309077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309079 : Forces 13 101 13 [1,7,0,5,0,3,0,10,11,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309080 : Forces 13 101 13 [1,7,12,5,0,3,0,10,11,9,4,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step309081 : Forces 13 101 13 [1,7,0,5,12,3,0,10,11,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309082 : Forces 13 101 13 [1,7,0,5,0,3,12,10,11,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step216315 : Forces 13 101 12 [1,7,0,5,0,3,0,10,11,9,4,2] [] Required := by
  refine splitGap ?_ step309079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309080⟩, True.intro⟩, step309081⟩, True.intro⟩, step309082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139289 : Forces 13 101 11 [1,7,0,5,0,3,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step216311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216312⟩, True.intro⟩, step216313⟩, True.intro⟩, step216314⟩, True.intro⟩, step216315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216316 : Forces 13 101 12 [1,7,0,5,0,3,0,0,10,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216317 : Forces 13 101 12 [1,7,11,5,0,3,0,0,10,9,4,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step216318 : Forces 13 101 12 [1,7,0,5,11,3,0,0,10,9,4,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step309083 : Forces 13 101 13 [1,7,0,5,0,3,11,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step309084 : Forces 13 101 13 [1,7,12,5,0,3,11,0,10,9,4,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step309085 : Forces 13 101 13 [1,7,0,5,12,3,11,0,10,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309086 : Forces 13 101 13 [1,7,0,5,0,3,11,12,10,9,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step216319 : Forces 13 101 12 [1,7,0,5,0,3,11,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step309083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309084⟩, True.intro⟩, step309085⟩, True.intro⟩, True.intro⟩, step309086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309087 : Forces 13 101 13 [1,7,0,5,0,3,0,11,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309088 : Forces 13 101 13 [1,7,12,5,0,3,0,11,10,9,4,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step309089 : Forces 13 101 13 [1,7,0,5,12,3,0,11,10,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step309090 : Forces 13 101 13 [1,7,0,5,0,3,12,11,10,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step216320 : Forces 13 101 12 [1,7,0,5,0,3,0,11,10,9,4,2] [] Required := by
  refine splitGap ?_ step309087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309088⟩, True.intro⟩, step309089⟩, True.intro⟩, step309090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139290 : Forces 13 101 11 [1,7,0,5,0,3,0,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step216316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216317⟩, True.intro⟩, step216318⟩, True.intro⟩, step216319⟩, step216320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78965 : Forces 13 101 10 [1,7,0,5,0,3,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step139285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139286⟩, True.intro⟩, step139287⟩, True.intro⟩, step139288⟩, step139289⟩, step139290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37528 : Forces 13 101 9 [1,7,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78960⟩, True.intro⟩, step78961⟩, True.intro⟩, step78962⟩, step78963⟩, step78964⟩, step78965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16859 : Forces 13 101 8 [1,7,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step37528
  decide +kernel

end Pure13L101
