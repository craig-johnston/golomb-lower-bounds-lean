import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63602 : Forces 13 101 10 [1,7,0,5,0,3,0,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step63603 : Forces 13 101 10 [1,7,9,5,0,3,0,0,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x6574d120e61a3148),(1,p 0x6534d120e61a3148)] ?_
  decide +kernel

theorem step63604 : Forces 13 101 10 [1,7,0,5,9,3,0,0,0,0,2,4] [] Required := by
  refine priced 40 [(3,p 0x32cb2992730839441c834618830c2),(1,p 0x195d344739839ca24318818c2),(3,p 0xba689e39cc),(1,p 0xba64210)] ?_
  decide +kernel

theorem step117430 : Forces 13 101 11 [1,7,0,5,0,3,9,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step117431 : Forces 13 101 11 [1,7,10,5,0,3,9,0,0,0,2,4] [] Required := by
  refine priced 10000 [(435,p 0x6594c941c4a0c3c72902946),(435,p 0x32ca64a0e21061e3148),(434,p 0x32ba64a0e21061e3148),(870,p 0x194d321071a2948),(435,p 0x264210)] ?_
  decide +kernel

theorem step117432 : Forces 13 101 11 [1,7,0,5,10,3,9,0,0,0,2,4] [] Required := by
  refine priced 9995 [(123,p 0x1965931071683094144a083c718838c2),(618,p 0xcb29928388418420a24418820c2),(123,p 0x6594c941c420c24418820c2),(617,p 0x6574c941c420c24418820c2),(371,p 0xba64210)] ?_
  decide +kernel

theorem step187256 : Forces 13 101 12 [1,7,0,5,0,3,9,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187257 : Forces 13 101 12 [1,7,11,5,0,3,9,10,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step187258 : Forces 13 101 12 [1,7,0,5,11,3,9,10,0,0,2,4] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step361174 : Forces 13 101 14 [1,7,0,5,0,3,9,10,11,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step361175 : Forces 13 101 14 [1,7,13,5,0,3,9,10,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step361176 : Forces 13 101 14 [1,7,0,5,13,3,9,10,11,0,2,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step361177 : Forces 13 101 14 [1,7,0,5,0,3,9,10,11,13,2,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step275385 : Forces 13 101 13 [1,7,0,5,0,3,9,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step361174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361175⟩, True.intro⟩, step361176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187259 : Forces 13 101 12 [1,7,0,5,0,3,9,10,11,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275385
  decide +kernel

theorem step410004 : Forces 13 101 15 [1,7,0,5,0,3,9,10,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410005 : Forces 13 101 15 [1,7,14,5,0,3,9,10,0,11,2,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step410006 : Forces 13 101 15 [1,7,0,5,14,3,9,10,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step434810 : Forces 13 101 16 [1,7,0,5,0,3,9,10,14,11,2,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step434811 : Forces 13 101 16 [1,7,15,5,0,3,9,10,14,11,2,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step434812 : Forces 13 101 16 [1,7,0,5,15,3,9,10,14,11,2,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step410007 : Forces 13 101 15 [1,7,0,5,0,3,9,10,14,11,2,4] [] Required := by
  refine splitGap ?_ step434810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434811⟩, True.intro⟩, step434812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361178 : Forces 13 101 14 [1,7,0,5,0,3,9,10,0,11,2,4] [] Required := by
  refine splitGap ?_ step410004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410005⟩, True.intro⟩, step410006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275386 : Forces 13 101 13 [1,7,0,5,0,3,9,10,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361178
  decide +kernel

theorem step187260 : Forces 13 101 12 [1,7,0,5,0,3,9,10,0,11,2,4] [] Required := by
  refine advance 5 7 ?_ step275386
  decide +kernel

theorem step117433 : Forces 13 101 11 [1,7,0,5,0,3,9,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step187256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187257⟩, True.intro⟩, step187258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187259⟩, step187260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117434 : Forces 13 101 11 [1,7,0,5,0,3,9,0,10,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step117435 : Forces 13 101 11 [1,7,0,5,0,3,9,0,0,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63605 : Forces 13 101 10 [1,7,0,5,0,3,9,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117431⟩, True.intro⟩, step117432⟩, True.intro⟩, True.intro⟩, step117433⟩, step117434⟩, step117435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117436 : Forces 13 101 11 [1,7,0,5,0,3,0,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117437 : Forces 13 101 11 [1,7,10,5,0,3,0,9,0,0,2,4] [] Required := by
  refine priced 10001 [(345,p 0x1964c4a099273111ca40c51862883142),(1379,p 0x32b92941120e61a3148)] ?_
  decide +kernel

theorem step117438 : Forces 13 101 11 [1,7,0,5,10,3,0,9,0,0,2,4] [] Required := by
  refine priced 9997 [(208,p 0x1964c4a0b92730939441c834618830c2),(625,p 0x1964c4a0992730839441c834618830c2),(1042,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step187261 : Forces 13 101 12 [1,7,0,5,0,3,10,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187262 : Forces 13 101 12 [1,7,11,5,0,3,10,9,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step187263 : Forces 13 101 12 [1,7,0,5,11,3,10,9,0,0,2,4] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step275387 : Forces 13 101 13 [1,7,0,5,0,3,10,9,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275388 : Forces 13 101 13 [1,7,12,5,0,3,10,9,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275389 : Forces 13 101 13 [1,7,0,5,12,3,10,9,11,0,2,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step275390 : Forces 13 101 13 [1,7,0,5,0,3,10,9,11,12,2,4] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step187264 : Forces 13 101 12 [1,7,0,5,0,3,10,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step275387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275388⟩, True.intro⟩, step275389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187265 : Forces 13 101 12 [1,7,0,5,0,3,10,9,0,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117439 : Forces 13 101 11 [1,7,0,5,0,3,10,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step187261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187262⟩, True.intro⟩, step187263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187264⟩, step187265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187266 : Forces 13 101 12 [1,7,0,5,0,3,0,9,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187267 : Forces 13 101 12 [1,7,11,5,0,3,0,9,10,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step187268 : Forces 13 101 12 [1,7,0,5,11,3,0,9,10,0,2,4] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step275391 : Forces 13 101 13 [1,7,0,5,0,3,11,9,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275392 : Forces 13 101 13 [1,7,12,5,0,3,11,9,10,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275393 : Forces 13 101 13 [1,7,0,5,12,3,11,9,10,0,2,4] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step275394 : Forces 13 101 13 [1,7,0,5,0,3,11,9,10,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187269 : Forces 13 101 12 [1,7,0,5,0,3,11,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step275391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275392⟩, True.intro⟩, step275393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187270 : Forces 13 101 12 [1,7,0,5,0,3,0,9,10,11,2,4] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step117440 : Forces 13 101 11 [1,7,0,5,0,3,0,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step187266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187267⟩, True.intro⟩, step187268⟩, True.intro⟩, step187269⟩, True.intro⟩, True.intro⟩, step187270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187271 : Forces 13 101 12 [1,7,0,5,0,3,0,9,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187272 : Forces 13 101 12 [1,7,11,5,0,3,0,9,0,10,2,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step187273 : Forces 13 101 12 [1,7,0,5,11,3,0,9,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step361179 : Forces 13 101 14 [1,7,0,5,0,3,11,9,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361180 : Forces 13 101 14 [1,7,13,5,0,3,11,9,0,10,2,4] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step361181 : Forces 13 101 14 [1,7,0,5,13,3,11,9,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step361182 : Forces 13 101 14 [1,7,0,5,0,3,11,9,13,10,2,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step275395 : Forces 13 101 13 [1,7,0,5,0,3,11,9,0,10,2,4] [] Required := by
  refine splitGap ?_ step361179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361180⟩, True.intro⟩, step361181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187274 : Forces 13 101 12 [1,7,0,5,0,3,11,9,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275395
  decide +kernel

theorem step187275 : Forces 13 101 12 [1,7,0,5,0,3,0,9,11,10,2,4] [] Required := by
  refine priced 9998 [(769,p 0x1324e61e39482c418820c2),(769,p 0x1120e61e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step117441 : Forces 13 101 11 [1,7,0,5,0,3,0,9,0,10,2,4] [] Required := by
  refine splitGap ?_ step187271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187272⟩, True.intro⟩, step187273⟩, True.intro⟩, step187274⟩, True.intro⟩, step187275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63606 : Forces 13 101 10 [1,7,0,5,0,3,0,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step117436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117437⟩, True.intro⟩, step117438⟩, True.intro⟩, step117439⟩, True.intro⟩, step117440⟩, step117441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117442 : Forces 13 101 11 [1,7,0,5,0,3,0,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117443 : Forces 13 101 11 [1,7,10,5,0,3,0,0,9,0,2,4] [] Required := by
  refine priced 10002 [(833,p 0x64c5249a649cc3c62903146),(417,p 0x64c5249a641cc3c62902946),(417,p 0x3262924d120e61a3148)] ?_
  decide +kernel

theorem step187276 : Forces 13 101 12 [1,7,0,5,10,3,0,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step187277 : Forces 13 101 12 [1,7,11,5,10,3,0,0,9,0,2,4] [] Required := by
  refine collision 1 3 3 6 18 ?_
  decide +kernel

theorem step187278 : Forces 13 101 12 [1,7,0,5,10,3,11,0,9,0,2,4] [] Required := by
  refine priced 9999 [(820,p 0x64c524b928389418420a34418820c2),(491,p 0x3262924c941c420c2c418820c2),(164,p 0xc5284210)] ?_
  decide +kernel

theorem step187279 : Forces 13 101 12 [1,7,0,5,10,3,0,11,9,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187280 : Forces 13 101 12 [1,7,0,5,10,3,0,0,9,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117444 : Forces 13 101 11 [1,7,0,5,10,3,0,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step187276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187278⟩, step187279⟩, True.intro⟩, step187280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187281 : Forces 13 101 12 [1,7,0,5,0,3,10,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step187282 : Forces 13 101 12 [1,7,11,5,0,3,10,0,9,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c420c3c62902946),(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step187283 : Forces 13 101 12 [1,7,0,5,11,3,10,0,9,0,2,4] [] Required := by
  refine priced 9999 [(820,p 0x64c524b928389418420a34418820c2),(491,p 0x3262924c941c420c2c418820c2),(164,p 0xc5284210)] ?_
  decide +kernel

theorem step275396 : Forces 13 101 13 [1,7,0,5,0,3,10,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275397 : Forces 13 101 13 [1,7,12,5,0,3,10,11,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275398 : Forces 13 101 13 [1,7,0,5,12,3,10,11,9,0,2,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step275399 : Forces 13 101 13 [1,7,0,5,0,3,10,11,9,12,2,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step187284 : Forces 13 101 12 [1,7,0,5,0,3,10,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275397⟩, True.intro⟩, step275398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187285 : Forces 13 101 12 [1,7,0,5,0,3,10,0,9,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117445 : Forces 13 101 11 [1,7,0,5,0,3,10,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step187281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187282⟩, True.intro⟩, step187283⟩, True.intro⟩, True.intro⟩, step187284⟩, True.intro⟩, step187285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187286 : Forces 13 101 12 [1,7,0,5,0,3,0,10,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187287 : Forces 13 101 12 [1,7,11,5,0,3,0,10,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step187288 : Forces 13 101 12 [1,7,0,5,11,3,0,10,9,0,2,4] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step275400 : Forces 13 101 13 [1,7,0,5,0,3,11,10,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275401 : Forces 13 101 13 [1,7,12,5,0,3,11,10,9,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275402 : Forces 13 101 13 [1,7,0,5,12,3,11,10,9,0,2,4] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step275403 : Forces 13 101 13 [1,7,0,5,0,3,11,10,9,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187289 : Forces 13 101 12 [1,7,0,5,0,3,11,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step275400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275401⟩, True.intro⟩, step275402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187290 : Forces 13 101 12 [1,7,0,5,0,3,0,10,9,11,2,4] [] Required := by
  refine priced 9998 [(769,p 0x1324e61e39482c418820c2),(769,p 0x1120e61e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step117446 : Forces 13 101 11 [1,7,0,5,0,3,0,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step187286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187287⟩, True.intro⟩, step187288⟩, True.intro⟩, step187289⟩, True.intro⟩, True.intro⟩, step187290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117447 : Forces 13 101 11 [1,7,0,5,0,3,0,0,9,10,2,4] [] Required := by
  refine priced 16 [(2,p 0x5d320e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step63607 : Forces 13 101 10 [1,7,0,5,0,3,0,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step117442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117443⟩, True.intro⟩, step117444⟩, True.intro⟩, step117445⟩, step117446⟩, True.intro⟩, step117447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117448 : Forces 13 101 11 [1,7,0,5,0,3,0,0,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117449 : Forces 13 101 11 [1,7,10,5,0,3,0,0,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step117450 : Forces 13 101 11 [1,7,0,5,10,3,0,0,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step117451 : Forces 13 101 11 [1,7,0,5,0,3,10,0,0,9,2,4] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e21061e314824418820c2),(1666,p 0x4c8420294a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step275404 : Forces 13 101 13 [1,7,0,5,0,3,0,10,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275405 : Forces 13 101 13 [1,7,12,5,0,3,0,10,0,9,2,4] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step275406 : Forces 13 101 13 [1,7,0,5,12,3,0,10,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step275407 : Forces 13 101 13 [1,7,0,5,0,3,12,10,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step361183 : Forces 13 101 14 [1,7,0,5,0,3,0,10,12,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361184 : Forces 13 101 14 [1,7,13,5,0,3,0,10,12,9,2,4] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step361185 : Forces 13 101 14 [1,7,0,5,13,3,0,10,12,9,2,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step361186 : Forces 13 101 14 [1,7,0,5,0,3,13,10,12,9,2,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step275408 : Forces 13 101 13 [1,7,0,5,0,3,0,10,12,9,2,4] [] Required := by
  refine splitGap ?_ step361183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361184⟩, True.intro⟩, step361185⟩, True.intro⟩, step361186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187291 : Forces 13 101 12 [1,7,0,5,0,3,0,10,0,9,2,4] [] Required := by
  refine splitGap ?_ step275404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275405⟩, True.intro⟩, step275406⟩, True.intro⟩, step275407⟩, True.intro⟩, step275408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117452 : Forces 13 101 11 [1,7,0,5,0,3,0,10,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187291
  decide +kernel

theorem step117453 : Forces 13 101 11 [1,7,0,5,0,3,0,0,10,9,2,4] [] Required := by
  refine priced 16 [(2,p 0x5d320e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step63608 : Forces 13 101 10 [1,7,0,5,0,3,0,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step117448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117449⟩, True.intro⟩, step117450⟩, True.intro⟩, step117451⟩, step117452⟩, step117453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29924 : Forces 13 101 9 [1,7,0,5,0,3,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63603⟩, True.intro⟩, step63604⟩, True.intro⟩, step63605⟩, step63606⟩, step63607⟩, step63608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13763 : Forces 13 101 8 [1,7,0,5,0,3,0,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29924
  decide +kernel

theorem step13764 : Forces 13 101 8 [1,0,7,5,0,3,0,0,0,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x6594d320e61e314814a3122082)] ?_
  decide +kernel

theorem step13765 : Forces 13 101 8 [1,0,0,5,7,3,0,0,0,0,2,4] [] Required := by
  refine priced 10002 [(203,p 0x65965324e610728839079a3082),(565,p 0x65965324e61072873905962882),(204,p 0x6595d320e61072873905962882),(68,p 0x32ca678e730739448a1082),(237,p 0x329a278e730739438a1082),(68,p 0x194d13c739838a1082),(45,p 0x65321080a1082)] ?_
  decide +kernel

theorem step29925 : Forces 13 101 9 [1,0,0,5,0,3,7,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step29926 : Forces 13 101 9 [1,8,0,5,0,3,7,0,0,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x32ca64a0e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step29927 : Forces 13 101 9 [1,0,8,5,0,3,7,0,0,0,2,4] [] Required := by
  refine priced 10001 [(40,p 0x32cb2620e310626414820a31e3882),(181,p 0x32cb2620e2d0622414820a31a3082),(60,p 0x32ca64a0e21061e394818a3122082),(904,p 0x19653250710830f18a4122082),(60,p 0x195d3250710830f18a4122082),(261,p 0x194d3210710830d18a4122082)] ?_
  decide +kernel

theorem step29928 : Forces 13 101 9 [1,0,0,5,8,3,7,0,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step63609 : Forces 13 101 10 [1,0,0,5,0,3,7,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step63610 : Forces 13 101 10 [1,9,0,5,0,3,7,8,0,0,2,4] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step63611 : Forces 13 101 10 [1,0,9,5,0,3,7,8,0,0,2,4] [] Required := by
  refine priced 9996 [(270,p 0x1964c4a0624e2d2622414820a31a3082),(135,p 0x1964a4a04a4e25261e394818a3122082),(676,p 0x659252812938f18a4122082),(405,p 0x32992940d14a4122082)] ?_
  decide +kernel

theorem step63612 : Forces 13 101 10 [1,0,0,5,9,3,7,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step63613 : Forces 13 101 10 [1,0,0,5,0,3,7,8,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63614 : Forces 13 101 10 [1,0,0,5,0,3,7,8,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29929 : Forces 13 101 9 [1,0,0,5,0,3,7,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63610⟩, step63611⟩, True.intro⟩, step63612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63613⟩, step63614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29930 : Forces 13 101 9 [1,0,0,5,0,3,7,0,8,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step29931 : Forces 13 101 9 [1,0,0,5,0,3,7,0,0,8,2,4] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step13766 : Forces 13 101 8 [1,0,0,5,0,3,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29926⟩, step29927⟩, True.intro⟩, step29928⟩, True.intro⟩, True.intro⟩, step29929⟩, step29930⟩, step29931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29932 : Forces 13 101 9 [1,0,0,5,0,3,0,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step117454 : Forces 13 101 11 [1,8,0,5,0,3,0,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117455 : Forces 13 101 11 [1,8,10,5,0,3,0,7,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step117456 : Forces 13 101 11 [1,8,0,5,10,3,0,7,0,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step187292 : Forces 13 101 12 [1,8,0,5,0,3,10,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187293 : Forces 13 101 12 [1,8,11,5,0,3,10,7,0,0,2,4] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step187294 : Forces 13 101 12 [1,8,0,5,11,3,10,7,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0xcb26250312718930b4944a4844818838c2),(1153,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step275409 : Forces 13 101 13 [1,8,0,5,0,3,10,7,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275410 : Forces 13 101 13 [1,8,12,5,0,3,10,7,11,0,2,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step275411 : Forces 13 101 13 [1,8,0,5,12,3,10,7,11,0,2,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step275412 : Forces 13 101 13 [1,8,0,5,0,3,10,7,11,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step187295 : Forces 13 101 12 [1,8,0,5,0,3,10,7,11,0,2,4] [] Required := by
  refine splitGap ?_ step275409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275410⟩, True.intro⟩, step275411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187296 : Forces 13 101 12 [1,8,0,5,0,3,10,7,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step117457 : Forces 13 101 11 [1,8,0,5,0,3,10,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step187292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187293⟩, True.intro⟩, step187294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187295⟩, step187296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187297 : Forces 13 101 12 [1,8,0,5,0,3,0,7,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275413 : Forces 13 101 13 [1,8,11,5,0,3,0,7,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275414 : Forces 13 101 13 [1,8,11,5,12,3,0,7,10,0,2,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step275415 : Forces 13 101 13 [1,8,11,5,0,3,12,7,10,0,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step275416 : Forces 13 101 13 [1,8,11,5,0,3,0,7,10,12,2,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step187298 : Forces 13 101 12 [1,8,11,5,0,3,0,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step275413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275414⟩, True.intro⟩, step275415⟩, True.intro⟩, True.intro⟩, step275416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187299 : Forces 13 101 12 [1,8,0,5,11,3,0,7,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step275417 : Forces 13 101 13 [1,8,0,5,0,3,11,7,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275418 : Forces 13 101 13 [1,8,12,5,0,3,11,7,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step275419 : Forces 13 101 13 [1,8,0,5,12,3,11,7,10,0,2,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step275420 : Forces 13 101 13 [1,8,0,5,0,3,11,7,10,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step187300 : Forces 13 101 12 [1,8,0,5,0,3,11,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step275417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275418⟩, True.intro⟩, step275419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187301 : Forces 13 101 12 [1,8,0,5,0,3,0,7,10,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step117458 : Forces 13 101 11 [1,8,0,5,0,3,0,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step187297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187298⟩, True.intro⟩, step187299⟩, True.intro⟩, step187300⟩, True.intro⟩, True.intro⟩, step187301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187302 : Forces 13 101 12 [1,8,0,5,0,3,0,7,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187303 : Forces 13 101 12 [1,8,11,5,0,3,0,7,0,10,2,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step187304 : Forces 13 101 12 [1,8,0,5,11,3,0,7,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step361187 : Forces 13 101 14 [1,8,0,5,0,3,11,7,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361188 : Forces 13 101 14 [1,8,13,5,0,3,11,7,0,10,2,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step361189 : Forces 13 101 14 [1,8,0,5,13,3,11,7,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step361190 : Forces 13 101 14 [1,8,0,5,0,3,11,7,13,10,2,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step275421 : Forces 13 101 13 [1,8,0,5,0,3,11,7,0,10,2,4] [] Required := by
  refine splitGap ?_ step361187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361188⟩, True.intro⟩, step361189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187305 : Forces 13 101 12 [1,8,0,5,0,3,11,7,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275421
  decide +kernel

theorem step187306 : Forces 13 101 12 [1,8,0,5,0,3,0,7,11,10,2,4] [] Required := by
  refine priced 9998 [(769,p 0x1324e61e39482c418820c2),(769,p 0x1120e61e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step117459 : Forces 13 101 11 [1,8,0,5,0,3,0,7,0,10,2,4] [] Required := by
  refine splitGap ?_ step187302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187303⟩, True.intro⟩, step187304⟩, True.intro⟩, step187305⟩, True.intro⟩, step187306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63615 : Forces 13 101 10 [1,8,0,5,0,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step117454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117455⟩, True.intro⟩, step117456⟩, True.intro⟩, step117457⟩, True.intro⟩, step117458⟩, step117459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29933 : Forces 13 101 9 [1,8,0,5,0,3,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63615
  decide +kernel

theorem step29934 : Forces 13 101 9 [1,0,8,5,0,3,0,7,0,0,2,4] [] Required := by
  refine priced 10000 [(43,p 0x32c98941324e62241481ca31a3082),(302,p 0x32c98941324e622394818a3122082),(258,p 0x32c96941324e61e314818a3122082),(431,p 0x32c94941320e61e314818a3122082),(604,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step29935 : Forces 13 101 9 [1,0,0,5,8,3,0,7,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step63616 : Forces 13 101 10 [1,0,0,5,0,3,8,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step275422 : Forces 13 101 13 [1,9,0,5,0,3,8,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step361191 : Forces 13 101 14 [1,9,12,5,0,3,8,7,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step361192 : Forces 13 101 14 [1,9,12,5,13,3,8,7,0,0,2,4] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step361193 : Forces 13 101 14 [1,9,12,5,0,3,8,7,13,0,2,4] [] Required := by
  refine priced 10002 [(556,p 0x3262922948223948),(555,p 0x1931491e3948),(556,p 0x192d491e3148)] ?_
  decide +kernel

theorem step361194 : Forces 13 101 14 [1,9,12,5,0,3,8,7,0,13,2,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step275423 : Forces 13 101 13 [1,9,12,5,0,3,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step361191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361193⟩, step361194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275424 : Forces 13 101 13 [1,9,0,5,12,3,8,7,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step275425 : Forces 13 101 13 [1,9,0,5,0,3,8,7,12,0,2,4] [] Required := by
  refine priced 9996 [(370,p 0xc98a48c520628e31462649483c618830c2),(741,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step275426 : Forces 13 101 13 [1,9,0,5,0,3,8,7,0,12,2,4] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step187307 : Forces 13 101 12 [1,9,0,5,0,3,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275423⟩, True.intro⟩, step275424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275425⟩, step275426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117460 : Forces 13 101 11 [1,9,0,5,0,3,8,7,0,0,2,4] [] Required := by
  refine advance 5 7 ?_ step187307
  decide +kernel

theorem step63617 : Forces 13 101 10 [1,9,0,5,0,3,8,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117460
  decide +kernel

theorem step63618 : Forces 13 101 10 [1,0,9,5,0,3,8,7,0,0,2,4] [] Required := by
  refine priced 9996 [(270,p 0x1964c4a0624e2d2622414820a31a3082),(135,p 0x1964a4a04a4e25261e394818a3122082),(676,p 0x659252812938f18a4122082),(405,p 0x32992940d14a4122082)] ?_
  decide +kernel

theorem step63619 : Forces 13 101 10 [1,0,0,5,9,3,8,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step63620 : Forces 13 101 10 [1,0,0,5,0,3,8,7,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63621 : Forces 13 101 10 [1,0,0,5,0,3,8,7,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29936 : Forces 13 101 9 [1,0,0,5,0,3,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63617⟩, step63618⟩, True.intro⟩, step63619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63620⟩, step63621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29937 : Forces 13 101 9 [1,0,0,5,0,3,0,7,8,0,2,4] [] Required := by
  refine priced 33 [(1,p 0x32629231482649cc4472906962882),(1,p 0x3262922d482649cc3c72906922082),(2,p 0x3262922d482649cc3c72905922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step63622 : Forces 13 101 10 [1,0,0,5,0,3,0,7,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step63623 : Forces 13 101 10 [1,9,0,5,0,3,0,7,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63624 : Forces 13 101 10 [1,0,9,5,0,3,0,7,0,8,2,4] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step63625 : Forces 13 101 10 [1,0,0,5,9,3,0,7,0,8,2,4] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step63626 : Forces 13 101 10 [1,0,0,5,0,3,9,7,0,8,2,4] [] Required := by
  refine priced 9998 [(526,p 0xc98940c49c5a4c44829079a3082),(527,p 0x4a5234629048a1082),(263,p 0x94a448a1082),(1316,p 0x94a438a1082),(263,p 0x38a1082)] ?_
  decide +kernel

theorem step63627 : Forces 13 101 10 [1,0,0,5,0,3,0,7,9,8,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step29938 : Forces 13 101 9 [1,0,0,5,0,3,0,7,0,8,2,4] [] Required := by
  refine splitGap ?_ step63622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63623⟩, step63624⟩, True.intro⟩, step63625⟩, True.intro⟩, step63626⟩, True.intro⟩, step63627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13767 : Forces 13 101 8 [1,0,0,5,0,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29933⟩, step29934⟩, True.intro⟩, step29935⟩, True.intro⟩, step29936⟩, True.intro⟩, step29937⟩, step29938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13768 : Forces 13 101 8 [1,0,0,5,0,3,0,0,7,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082)] ?_
  decide +kernel

end Pure13L101
