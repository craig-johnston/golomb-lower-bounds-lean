import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step135826 : Forces 13 101 11 [1,4,0,9,3,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135827 : Forces 13 101 11 [1,4,10,9,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step135828 : Forces 13 101 11 [1,4,0,9,3,10,7,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xcb29928388418420a2c518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step212521 : Forces 13 101 12 [1,4,0,9,3,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step212522 : Forces 13 101 12 [1,4,11,9,3,0,7,10,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step378269 : Forces 13 101 14 [1,4,0,9,3,11,7,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step378270 : Forces 13 101 14 [1,4,13,9,3,11,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step378271 : Forces 13 101 14 [1,4,0,9,3,11,7,10,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378272 : Forces 13 101 14 [1,4,0,9,3,11,7,10,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step305235 : Forces 13 101 13 [1,4,0,9,3,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step378269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378271⟩, step378272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212523 : Forces 13 101 12 [1,4,0,9,3,11,7,10,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305235
  decide +kernel

theorem step378273 : Forces 13 101 14 [1,4,0,9,3,0,7,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378274 : Forces 13 101 14 [1,4,13,9,3,0,7,10,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step418944 : Forces 13 101 15 [1,4,0,9,3,13,7,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418945 : Forces 13 101 15 [1,4,14,9,3,13,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step418946 : Forces 13 101 15 [1,4,0,9,3,13,7,10,11,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step378275 : Forces 13 101 14 [1,4,0,9,3,13,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step418944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378276 : Forces 13 101 14 [1,4,0,9,3,0,7,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305236 : Forces 13 101 13 [1,4,0,9,3,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step378273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378274⟩, True.intro⟩, True.intro⟩, step378275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212524 : Forces 13 101 12 [1,4,0,9,3,0,7,10,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305236
  decide +kernel

theorem step212525 : Forces 13 101 12 [1,4,0,9,3,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step135829 : Forces 13 101 11 [1,4,0,9,3,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step212521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212522⟩, True.intro⟩, True.intro⟩, step212523⟩, True.intro⟩, True.intro⟩, step212524⟩, step212525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212526 : Forces 13 101 12 [1,4,0,9,3,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212527 : Forces 13 101 12 [1,4,11,9,3,0,7,0,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step378277 : Forces 13 101 14 [1,4,0,9,3,11,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378278 : Forces 13 101 14 [1,4,13,9,3,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step378279 : Forces 13 101 14 [1,4,0,9,3,11,7,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378280 : Forces 13 101 14 [1,4,0,9,3,11,7,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step305237 : Forces 13 101 13 [1,4,0,9,3,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step378277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378279⟩, True.intro⟩, step378280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212528 : Forces 13 101 12 [1,4,0,9,3,11,7,0,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305237
  decide +kernel

theorem step378281 : Forces 13 101 14 [1,4,0,9,3,0,7,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378282 : Forces 13 101 14 [1,4,13,9,3,0,7,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step418947 : Forces 13 101 15 [1,4,0,9,3,13,7,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418948 : Forces 13 101 15 [1,4,14,9,3,13,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step418949 : Forces 13 101 15 [1,4,0,9,3,13,7,11,10,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step378283 : Forces 13 101 14 [1,4,0,9,3,13,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step418947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378284 : Forces 13 101 14 [1,4,0,9,3,0,7,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305238 : Forces 13 101 13 [1,4,0,9,3,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step378281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378282⟩, True.intro⟩, True.intro⟩, step378283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212529 : Forces 13 101 12 [1,4,0,9,3,0,7,11,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305238
  decide +kernel

theorem step378285 : Forces 13 101 14 [1,4,0,9,3,0,7,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378286 : Forces 13 101 14 [1,4,13,9,3,0,7,0,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418950 : Forces 13 101 15 [1,4,0,9,3,13,7,0,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418951 : Forces 13 101 15 [1,4,14,9,3,13,7,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418952 : Forces 13 101 15 [1,4,0,9,3,13,7,14,10,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step378287 : Forces 13 101 14 [1,4,0,9,3,13,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step418950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418953 : Forces 13 101 15 [1,4,0,9,3,0,7,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418954 : Forces 13 101 15 [1,4,14,9,3,0,7,13,10,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418955 : Forces 13 101 15 [1,4,0,9,3,14,7,13,10,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step378288 : Forces 13 101 14 [1,4,0,9,3,0,7,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step418953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418954⟩, True.intro⟩, True.intro⟩, step418955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305239 : Forces 13 101 13 [1,4,0,9,3,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step378285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378286⟩, True.intro⟩, True.intro⟩, step378287⟩, True.intro⟩, step378288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212530 : Forces 13 101 12 [1,4,0,9,3,0,7,0,10,11,6,2] [] Required := by
  refine advance 3 5 ?_ step305239
  decide +kernel

theorem step135830 : Forces 13 101 11 [1,4,0,9,3,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step212526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212527⟩, True.intro⟩, True.intro⟩, step212528⟩, True.intro⟩, step212529⟩, True.intro⟩, step212530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212531 : Forces 13 101 12 [1,4,0,9,3,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212532 : Forces 13 101 12 [1,4,11,9,3,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step212533 : Forces 13 101 12 [1,4,0,9,3,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step212534 : Forces 13 101 12 [1,4,0,9,3,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step378289 : Forces 13 101 14 [1,4,0,9,3,0,7,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378290 : Forces 13 101 14 [1,4,13,9,3,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step378291 : Forces 13 101 14 [1,4,0,9,3,13,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step418956 : Forces 13 101 15 [1,4,0,9,3,0,7,13,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418957 : Forces 13 101 15 [1,4,14,9,3,0,7,13,11,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step418958 : Forces 13 101 15 [1,4,0,9,3,14,7,13,11,10,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step378292 : Forces 13 101 14 [1,4,0,9,3,0,7,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step418956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418957⟩, True.intro⟩, True.intro⟩, step418958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305240 : Forces 13 101 13 [1,4,0,9,3,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step378289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378290⟩, True.intro⟩, True.intro⟩, step378291⟩, True.intro⟩, step378292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212535 : Forces 13 101 12 [1,4,0,9,3,0,7,0,11,10,6,2] [] Required := by
  refine advance 3 5 ?_ step305240
  decide +kernel

theorem step135831 : Forces 13 101 11 [1,4,0,9,3,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step212531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212532⟩, True.intro⟩, True.intro⟩, step212533⟩, True.intro⟩, step212534⟩, step212535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75852 : Forces 13 101 10 [1,4,0,9,3,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step135826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135827⟩, True.intro⟩, True.intro⟩, step135828⟩, True.intro⟩, step135829⟩, step135830⟩, step135831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135832 : Forces 13 101 11 [1,4,0,0,3,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step135833 : Forces 13 101 11 [1,4,10,0,3,9,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step212536 : Forces 13 101 12 [1,4,0,10,3,9,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step212537 : Forces 13 101 12 [1,4,11,10,3,9,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step418959 : Forces 13 101 15 [1,4,0,10,3,9,7,11,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step418960 : Forces 13 101 15 [1,4,14,10,3,9,7,11,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step418961 : Forces 13 101 15 [1,4,0,10,3,9,7,11,14,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520528e3c618830c2)] ?_
  decide +kernel

theorem step418962 : Forces 13 101 15 [1,4,0,10,3,9,7,11,0,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378293 : Forces 13 101 14 [1,4,0,10,3,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step418959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418961⟩, step418962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305241 : Forces 13 101 13 [1,4,0,10,3,9,7,11,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378293
  decide +kernel

theorem step212538 : Forces 13 101 12 [1,4,0,10,3,9,7,11,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305241
  decide +kernel

theorem step418963 : Forces 13 101 15 [1,4,0,10,3,9,7,0,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step418964 : Forces 13 101 15 [1,4,14,10,3,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step438751 : Forces 13 101 16 [1,4,0,10,3,9,7,14,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438752 : Forces 13 101 16 [1,4,15,10,3,9,7,14,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step438753 : Forces 13 101 16 [1,4,0,10,3,9,7,14,11,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step418965 : Forces 13 101 15 [1,4,0,10,3,9,7,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step438751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418966 : Forces 13 101 15 [1,4,0,10,3,9,7,0,11,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378294 : Forces 13 101 14 [1,4,0,10,3,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step418963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418965⟩, True.intro⟩, step418966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305242 : Forces 13 101 13 [1,4,0,10,3,9,7,0,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378294
  decide +kernel

theorem step212539 : Forces 13 101 12 [1,4,0,10,3,9,7,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305242
  decide +kernel

theorem step212540 : Forces 13 101 12 [1,4,0,10,3,9,7,0,0,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step135834 : Forces 13 101 11 [1,4,0,10,3,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step212536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212538⟩, step212539⟩, step212540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212541 : Forces 13 101 12 [1,4,0,0,3,9,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step212542 : Forces 13 101 12 [1,4,11,0,3,9,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step378295 : Forces 13 101 14 [1,4,0,11,3,9,7,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step378296 : Forces 13 101 14 [1,4,13,11,3,9,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step378297 : Forces 13 101 14 [1,4,0,11,3,9,7,10,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378298 : Forces 13 101 14 [1,4,0,11,3,9,7,10,0,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305243 : Forces 13 101 13 [1,4,0,11,3,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step378295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378297⟩, step378298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212543 : Forces 13 101 12 [1,4,0,11,3,9,7,10,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305243
  decide +kernel

theorem step378299 : Forces 13 101 14 [1,4,0,0,3,9,7,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378300 : Forces 13 101 14 [1,4,13,0,3,9,7,10,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step378301 : Forces 13 101 14 [1,4,0,13,3,9,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step378302 : Forces 13 101 14 [1,4,0,0,3,9,7,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305244 : Forces 13 101 13 [1,4,0,0,3,9,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step378299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378300⟩, step378301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212544 : Forces 13 101 12 [1,4,0,0,3,9,7,10,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305244
  decide +kernel

theorem step212545 : Forces 13 101 12 [1,4,0,0,3,9,7,10,0,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step135835 : Forces 13 101 11 [1,4,0,0,3,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step212541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212542⟩, step212543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212544⟩, step212545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212546 : Forces 13 101 12 [1,4,0,0,3,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step212547 : Forces 13 101 12 [1,4,11,0,3,9,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step378303 : Forces 13 101 14 [1,4,0,11,3,9,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378304 : Forces 13 101 14 [1,4,13,11,3,9,7,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step378305 : Forces 13 101 14 [1,4,0,11,3,9,7,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378306 : Forces 13 101 14 [1,4,0,11,3,9,7,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305245 : Forces 13 101 13 [1,4,0,11,3,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step378303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378305⟩, True.intro⟩, step378306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212548 : Forces 13 101 12 [1,4,0,11,3,9,7,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305245
  decide +kernel

theorem step378307 : Forces 13 101 14 [1,4,0,0,3,9,7,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378308 : Forces 13 101 14 [1,4,13,0,3,9,7,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step378309 : Forces 13 101 14 [1,4,0,13,3,9,7,11,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step378310 : Forces 13 101 14 [1,4,0,0,3,9,7,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305246 : Forces 13 101 13 [1,4,0,0,3,9,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step378307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378308⟩, step378309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212549 : Forces 13 101 12 [1,4,0,0,3,9,7,11,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305246
  decide +kernel

theorem step212550 : Forces 13 101 12 [1,4,0,0,3,9,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step135836 : Forces 13 101 11 [1,4,0,0,3,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step212546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212547⟩, step212548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212549⟩, True.intro⟩, step212550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135837 : Forces 13 101 11 [1,4,0,0,3,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step75853 : Forces 13 101 10 [1,4,0,0,3,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step135832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135833⟩, step135834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135835⟩, step135836⟩, step135837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135838 : Forces 13 101 11 [1,4,0,0,3,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212551 : Forces 13 101 12 [1,4,10,0,3,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212552 : Forces 13 101 12 [1,4,10,11,3,0,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212553 : Forces 13 101 12 [1,4,10,0,3,11,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step305247 : Forces 13 101 13 [1,4,10,0,3,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305248 : Forces 13 101 13 [1,4,10,12,3,0,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step305249 : Forces 13 101 13 [1,4,10,0,3,12,7,9,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step305250 : Forces 13 101 13 [1,4,10,0,3,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212554 : Forces 13 101 12 [1,4,10,0,3,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step305247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305248⟩, True.intro⟩, step305249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305251 : Forces 13 101 13 [1,4,10,0,3,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step305252 : Forces 13 101 13 [1,4,10,12,3,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step305253 : Forces 13 101 13 [1,4,10,0,3,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step378311 : Forces 13 101 14 [1,4,10,0,3,0,7,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step378312 : Forces 13 101 14 [1,4,10,13,3,0,7,9,12,11,6,2] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step378313 : Forces 13 101 14 [1,4,10,0,3,13,7,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step305254 : Forces 13 101 13 [1,4,10,0,3,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step378311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378312⟩, True.intro⟩, step378313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212555 : Forces 13 101 12 [1,4,10,0,3,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step305251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305252⟩, True.intro⟩, step305253⟩, True.intro⟩, True.intro⟩, step305254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135839 : Forces 13 101 11 [1,4,10,0,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step212551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212552⟩, True.intro⟩, step212553⟩, True.intro⟩, True.intro⟩, step212554⟩, step212555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212556 : Forces 13 101 12 [1,4,0,10,3,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step212557 : Forces 13 101 12 [1,4,11,10,3,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step305255 : Forces 13 101 13 [1,4,0,10,3,11,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step305256 : Forces 13 101 13 [1,4,12,10,3,11,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step305257 : Forces 13 101 13 [1,4,0,10,3,11,7,9,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step305258 : Forces 13 101 13 [1,4,0,10,3,11,7,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step212558 : Forces 13 101 12 [1,4,0,10,3,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step305255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305257⟩, step305258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305259 : Forces 13 101 13 [1,4,0,10,3,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305260 : Forces 13 101 13 [1,4,12,10,3,0,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step418967 : Forces 13 101 15 [1,4,0,10,3,12,7,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418968 : Forces 13 101 15 [1,4,14,10,3,12,7,9,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step418969 : Forces 13 101 15 [1,4,0,10,3,12,7,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378314 : Forces 13 101 14 [1,4,0,10,3,12,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step418967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305261 : Forces 13 101 13 [1,4,0,10,3,12,7,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378314
  decide +kernel

theorem step305262 : Forces 13 101 13 [1,4,0,10,3,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212559 : Forces 13 101 12 [1,4,0,10,3,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step305259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305260⟩, True.intro⟩, True.intro⟩, step305261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305263 : Forces 13 101 13 [1,4,0,10,3,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305264 : Forces 13 101 13 [1,4,12,10,3,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step305265 : Forces 13 101 13 [1,4,0,10,3,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step418970 : Forces 13 101 15 [1,4,0,10,3,0,7,9,12,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418971 : Forces 13 101 15 [1,4,14,10,3,0,7,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418972 : Forces 13 101 15 [1,4,0,10,3,14,7,9,12,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step378315 : Forces 13 101 14 [1,4,0,10,3,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step418970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418971⟩, True.intro⟩, True.intro⟩, step418972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305266 : Forces 13 101 13 [1,4,0,10,3,0,7,9,12,11,6,2] [] Required := by
  refine advance 3 5 ?_ step378315
  decide +kernel

theorem step212560 : Forces 13 101 12 [1,4,0,10,3,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step305263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305264⟩, True.intro⟩, True.intro⟩, step305265⟩, True.intro⟩, True.intro⟩, step305266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135840 : Forces 13 101 11 [1,4,0,10,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step212556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212557⟩, True.intro⟩, True.intro⟩, step212558⟩, True.intro⟩, True.intro⟩, step212559⟩, step212560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212561 : Forces 13 101 12 [1,4,0,0,3,10,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step212562 : Forces 13 101 12 [1,4,11,0,3,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step305267 : Forces 13 101 13 [1,4,0,11,3,10,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step305268 : Forces 13 101 13 [1,4,12,11,3,10,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step438754 : Forces 13 101 16 [1,4,0,11,3,10,7,9,12,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438755 : Forces 13 101 16 [1,4,15,11,3,10,7,9,12,0,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step438756 : Forces 13 101 16 [1,4,0,11,3,10,7,9,12,15,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step418973 : Forces 13 101 15 [1,4,0,11,3,10,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step438754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378316 : Forces 13 101 14 [1,4,0,11,3,10,7,9,12,0,6,2] [] Required := by
  refine advance 3 5 ?_ step418973
  decide +kernel

theorem step305269 : Forces 13 101 13 [1,4,0,11,3,10,7,9,12,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378316
  decide +kernel

theorem step305270 : Forces 13 101 13 [1,4,0,11,3,10,7,9,0,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step212563 : Forces 13 101 12 [1,4,0,11,3,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step305267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305269⟩, step305270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212564 : Forces 13 101 12 [1,4,0,0,3,10,7,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step212565 : Forces 13 101 12 [1,4,0,0,3,10,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step135841 : Forces 13 101 11 [1,4,0,0,3,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step212561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212562⟩, step212563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212564⟩, step212565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212566 : Forces 13 101 12 [1,4,0,0,3,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212567 : Forces 13 101 12 [1,4,11,0,3,0,7,9,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step305271 : Forces 13 101 13 [1,4,0,11,3,0,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305272 : Forces 13 101 13 [1,4,12,11,3,0,7,9,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step305273 : Forces 13 101 13 [1,4,0,11,3,12,7,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step378317 : Forces 13 101 14 [1,4,0,11,3,0,7,9,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step378318 : Forces 13 101 14 [1,4,13,11,3,0,7,9,10,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step378319 : Forces 13 101 14 [1,4,0,11,3,13,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step305274 : Forces 13 101 13 [1,4,0,11,3,0,7,9,10,12,6,2] [] Required := by
  refine splitGap ?_ step378317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378318⟩, True.intro⟩, True.intro⟩, step378319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212568 : Forces 13 101 12 [1,4,0,11,3,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step305271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305272⟩, True.intro⟩, True.intro⟩, step305273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305275 : Forces 13 101 13 [1,4,0,0,3,11,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305276 : Forces 13 101 13 [1,4,12,0,3,11,7,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step305277 : Forces 13 101 13 [1,4,0,12,3,11,7,9,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305278 : Forces 13 101 13 [1,4,0,0,3,11,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step212569 : Forces 13 101 12 [1,4,0,0,3,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step305275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305276⟩, step305277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212570 : Forces 13 101 12 [1,4,0,0,3,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step135842 : Forces 13 101 11 [1,4,0,0,3,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step212566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212567⟩, step212568⟩, True.intro⟩, step212569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135843 : Forces 13 101 11 [1,4,0,0,3,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step75854 : Forces 13 101 10 [1,4,0,0,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step135838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135839⟩, step135840⟩, True.intro⟩, step135841⟩, True.intro⟩, True.intro⟩, step135842⟩, step135843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135844 : Forces 13 101 11 [1,4,0,0,3,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212571 : Forces 13 101 12 [1,4,10,0,3,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212572 : Forces 13 101 12 [1,4,10,11,3,0,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212573 : Forces 13 101 12 [1,4,10,0,3,11,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step305279 : Forces 13 101 13 [1,4,10,0,3,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305280 : Forces 13 101 13 [1,4,10,12,3,0,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step305281 : Forces 13 101 13 [1,4,10,0,3,12,7,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step305282 : Forces 13 101 13 [1,4,10,0,3,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212574 : Forces 13 101 12 [1,4,10,0,3,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step305279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305280⟩, True.intro⟩, step305281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305283 : Forces 13 101 13 [1,4,10,0,3,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305284 : Forces 13 101 13 [1,4,10,12,3,0,7,0,9,11,6,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step305285 : Forces 13 101 13 [1,4,10,0,3,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step305286 : Forces 13 101 13 [1,4,10,0,3,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212575 : Forces 13 101 12 [1,4,10,0,3,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step305283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305284⟩, True.intro⟩, step305285⟩, True.intro⟩, step305286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135845 : Forces 13 101 11 [1,4,10,0,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step212571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212572⟩, True.intro⟩, step212573⟩, True.intro⟩, step212574⟩, True.intro⟩, step212575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212576 : Forces 13 101 12 [1,4,0,10,3,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212577 : Forces 13 101 12 [1,4,11,10,3,0,7,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step305287 : Forces 13 101 13 [1,4,0,10,3,11,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step305288 : Forces 13 101 13 [1,4,12,10,3,11,7,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step305289 : Forces 13 101 13 [1,4,0,10,3,11,7,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step305290 : Forces 13 101 13 [1,4,0,10,3,11,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step212578 : Forces 13 101 12 [1,4,0,10,3,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305289⟩, True.intro⟩, step305290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305291 : Forces 13 101 13 [1,4,0,10,3,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305292 : Forces 13 101 13 [1,4,12,10,3,0,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step418974 : Forces 13 101 15 [1,4,0,10,3,12,7,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418975 : Forces 13 101 15 [1,4,14,10,3,12,7,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step418976 : Forces 13 101 15 [1,4,0,10,3,12,7,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378320 : Forces 13 101 14 [1,4,0,10,3,12,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step418974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305293 : Forces 13 101 13 [1,4,0,10,3,12,7,11,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378320
  decide +kernel

theorem step305294 : Forces 13 101 13 [1,4,0,10,3,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212579 : Forces 13 101 12 [1,4,0,10,3,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step305291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305292⟩, True.intro⟩, True.intro⟩, step305293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305295 : Forces 13 101 13 [1,4,0,10,3,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305296 : Forces 13 101 13 [1,4,12,10,3,0,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step305297 : Forces 13 101 13 [1,4,0,10,3,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step305298 : Forces 13 101 13 [1,4,0,10,3,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212580 : Forces 13 101 12 [1,4,0,10,3,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step305295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305296⟩, True.intro⟩, True.intro⟩, step305297⟩, True.intro⟩, step305298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135846 : Forces 13 101 11 [1,4,0,10,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step212576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212577⟩, True.intro⟩, True.intro⟩, step212578⟩, True.intro⟩, step212579⟩, True.intro⟩, step212580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212581 : Forces 13 101 12 [1,4,0,0,3,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step305299 : Forces 13 101 13 [1,4,11,0,3,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step305300 : Forces 13 101 13 [1,4,11,12,3,10,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step418977 : Forces 13 101 15 [1,4,11,0,3,10,7,12,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418978 : Forces 13 101 15 [1,4,11,14,3,10,7,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step418979 : Forces 13 101 15 [1,4,11,0,3,10,7,12,9,14,6,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step378321 : Forces 13 101 14 [1,4,11,0,3,10,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step418977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305301 : Forces 13 101 13 [1,4,11,0,3,10,7,12,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378321
  decide +kernel

theorem step305302 : Forces 13 101 13 [1,4,11,0,3,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step212582 : Forces 13 101 12 [1,4,11,0,3,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305301⟩, True.intro⟩, step305302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305303 : Forces 13 101 13 [1,4,0,11,3,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step305304 : Forces 13 101 13 [1,4,12,11,3,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step438757 : Forces 13 101 16 [1,4,0,11,3,10,7,12,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438758 : Forces 13 101 16 [1,4,15,11,3,10,7,12,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step438759 : Forces 13 101 16 [1,4,0,11,3,10,7,12,9,15,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step418980 : Forces 13 101 15 [1,4,0,11,3,10,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step438757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378322 : Forces 13 101 14 [1,4,0,11,3,10,7,12,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step418980
  decide +kernel

theorem step305305 : Forces 13 101 13 [1,4,0,11,3,10,7,12,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378322
  decide +kernel

theorem step305306 : Forces 13 101 13 [1,4,0,11,3,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step212583 : Forces 13 101 12 [1,4,0,11,3,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305305⟩, True.intro⟩, step305306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212584 : Forces 13 101 12 [1,4,0,0,3,10,7,11,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step212585 : Forces 13 101 12 [1,4,0,0,3,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step135847 : Forces 13 101 11 [1,4,0,0,3,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step212581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212582⟩, step212583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212584⟩, True.intro⟩, step212585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212586 : Forces 13 101 12 [1,4,0,0,3,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step305307 : Forces 13 101 13 [1,4,11,0,3,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305308 : Forces 13 101 13 [1,4,11,12,3,0,7,10,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step305309 : Forces 13 101 13 [1,4,11,0,3,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step378323 : Forces 13 101 14 [1,4,11,0,3,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step378324 : Forces 13 101 14 [1,4,11,13,3,0,7,10,9,12,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step378325 : Forces 13 101 14 [1,4,11,0,3,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step305310 : Forces 13 101 13 [1,4,11,0,3,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step378323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378324⟩, True.intro⟩, step378325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212587 : Forces 13 101 12 [1,4,11,0,3,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step305307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305308⟩, True.intro⟩, step305309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305311 : Forces 13 101 13 [1,4,0,11,3,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305312 : Forces 13 101 13 [1,4,12,11,3,0,7,10,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step305313 : Forces 13 101 13 [1,4,0,11,3,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step378326 : Forces 13 101 14 [1,4,0,11,3,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step378327 : Forces 13 101 14 [1,4,13,11,3,0,7,10,9,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step378328 : Forces 13 101 14 [1,4,0,11,3,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step305314 : Forces 13 101 13 [1,4,0,11,3,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step378326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378327⟩, True.intro⟩, True.intro⟩, step378328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212588 : Forces 13 101 12 [1,4,0,11,3,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step305311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305312⟩, True.intro⟩, True.intro⟩, step305313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305315 : Forces 13 101 13 [1,4,0,0,3,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305316 : Forces 13 101 13 [1,4,12,0,3,11,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step305317 : Forces 13 101 13 [1,4,0,12,3,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305318 : Forces 13 101 13 [1,4,0,0,3,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step212589 : Forces 13 101 12 [1,4,0,0,3,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step305315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305316⟩, step305317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212590 : Forces 13 101 12 [1,4,0,0,3,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step135848 : Forces 13 101 11 [1,4,0,0,3,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step212586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212587⟩, step212588⟩, True.intro⟩, step212589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212591 : Forces 13 101 12 [1,4,0,0,3,0,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212592 : Forces 13 101 12 [1,4,11,0,3,0,7,0,9,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step305319 : Forces 13 101 13 [1,4,0,11,3,0,7,0,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305320 : Forces 13 101 13 [1,4,12,11,3,0,7,0,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step305321 : Forces 13 101 13 [1,4,0,11,3,12,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step305322 : Forces 13 101 13 [1,4,0,11,3,0,7,12,9,10,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212593 : Forces 13 101 12 [1,4,0,11,3,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step305319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305320⟩, True.intro⟩, True.intro⟩, step305321⟩, True.intro⟩, step305322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212594 : Forces 13 101 12 [1,4,0,0,3,11,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step212595 : Forces 13 101 12 [1,4,0,0,3,0,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step135849 : Forces 13 101 11 [1,4,0,0,3,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step212591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212592⟩, step212593⟩, True.intro⟩, step212594⟩, True.intro⟩, step212595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75855 : Forces 13 101 10 [1,4,0,0,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step135844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135845⟩, step135846⟩, True.intro⟩, step135847⟩, True.intro⟩, step135848⟩, True.intro⟩, step135849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135850 : Forces 13 101 11 [1,4,0,0,3,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135851 : Forces 13 101 11 [1,4,10,0,3,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step212596 : Forces 13 101 12 [1,4,0,10,3,0,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212597 : Forces 13 101 12 [1,4,11,10,3,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step305323 : Forces 13 101 13 [1,4,0,10,3,11,7,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step305324 : Forces 13 101 13 [1,4,12,10,3,11,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305325 : Forces 13 101 13 [1,4,0,10,3,11,7,12,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step305326 : Forces 13 101 13 [1,4,0,10,3,11,7,0,12,9,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step212598 : Forces 13 101 12 [1,4,0,10,3,11,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step305323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305325⟩, step305326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305327 : Forces 13 101 13 [1,4,0,10,3,0,7,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305328 : Forces 13 101 13 [1,4,12,10,3,0,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305329 : Forces 13 101 13 [1,4,0,10,3,12,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step418981 : Forces 13 101 15 [1,4,0,10,3,0,7,11,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418982 : Forces 13 101 15 [1,4,14,10,3,0,7,11,12,9,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step418983 : Forces 13 101 15 [1,4,0,10,3,14,7,11,12,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378329 : Forces 13 101 14 [1,4,0,10,3,0,7,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step418981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418982⟩, True.intro⟩, True.intro⟩, step418983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305330 : Forces 13 101 13 [1,4,0,10,3,0,7,11,12,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378329
  decide +kernel

theorem step212599 : Forces 13 101 12 [1,4,0,10,3,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step305327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305328⟩, True.intro⟩, True.intro⟩, step305329⟩, True.intro⟩, True.intro⟩, step305330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305331 : Forces 13 101 13 [1,4,0,10,3,0,7,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305332 : Forces 13 101 13 [1,4,12,10,3,0,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305333 : Forces 13 101 13 [1,4,0,10,3,12,7,0,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step418984 : Forces 13 101 15 [1,4,0,10,3,0,7,12,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418985 : Forces 13 101 15 [1,4,14,10,3,0,7,12,11,9,6,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step418986 : Forces 13 101 15 [1,4,0,10,3,14,7,12,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378330 : Forces 13 101 14 [1,4,0,10,3,0,7,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step418984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418985⟩, True.intro⟩, True.intro⟩, step418986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305334 : Forces 13 101 13 [1,4,0,10,3,0,7,12,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378330
  decide +kernel

theorem step212600 : Forces 13 101 12 [1,4,0,10,3,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step305331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305332⟩, True.intro⟩, True.intro⟩, step305333⟩, True.intro⟩, step305334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135852 : Forces 13 101 11 [1,4,0,10,3,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step212596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212597⟩, True.intro⟩, True.intro⟩, step212598⟩, True.intro⟩, step212599⟩, step212600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135853 : Forces 13 101 11 [1,4,0,0,3,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step135854 : Forces 13 101 11 [1,4,0,0,3,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step212601 : Forces 13 101 12 [1,4,0,0,3,0,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212602 : Forces 13 101 12 [1,4,11,0,3,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step305335 : Forces 13 101 13 [1,4,0,11,3,0,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305336 : Forces 13 101 13 [1,4,12,11,3,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305337 : Forces 13 101 13 [1,4,0,11,3,12,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305338 : Forces 13 101 13 [1,4,0,11,3,0,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212603 : Forces 13 101 12 [1,4,0,11,3,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step305335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305336⟩, True.intro⟩, True.intro⟩, step305337⟩, True.intro⟩, step305338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305339 : Forces 13 101 13 [1,4,0,0,3,11,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step305340 : Forces 13 101 13 [1,4,12,0,3,11,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305341 : Forces 13 101 13 [1,4,0,12,3,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step305342 : Forces 13 101 13 [1,4,0,0,3,11,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212604 : Forces 13 101 12 [1,4,0,0,3,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step305339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305340⟩, step305341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305343 : Forces 13 101 13 [1,4,0,0,3,0,7,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305344 : Forces 13 101 13 [1,4,12,0,3,0,7,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305345 : Forces 13 101 13 [1,4,0,12,3,0,7,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step305346 : Forces 13 101 13 [1,4,0,0,3,12,7,11,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step212605 : Forces 13 101 12 [1,4,0,0,3,0,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step305343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305344⟩, step305345⟩, True.intro⟩, step305346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135855 : Forces 13 101 11 [1,4,0,0,3,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step212601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212602⟩, step212603⟩, True.intro⟩, step212604⟩, True.intro⟩, step212605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75856 : Forces 13 101 10 [1,4,0,0,3,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step135850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135851⟩, step135852⟩, True.intro⟩, step135853⟩, True.intro⟩, step135854⟩, step135855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75857 : Forces 13 101 10 [1,4,0,0,3,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step135856 : Forces 13 101 11 [1,4,9,0,3,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step135857 : Forces 13 101 11 [1,4,9,10,3,0,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135858 : Forces 13 101 11 [1,4,9,0,3,10,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step212606 : Forces 13 101 12 [1,4,9,0,3,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212607 : Forces 13 101 12 [1,4,9,11,3,0,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212608 : Forces 13 101 12 [1,4,9,0,3,11,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305347 : Forces 13 101 13 [1,4,9,0,3,0,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305348 : Forces 13 101 13 [1,4,9,12,3,0,10,7,11,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446798 : Forces 13 101 17 [1,4,9,0,3,12,10,7,11,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446799 : Forces 13 101 17 [1,4,9,16,3,12,10,7,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step446800 : Forces 13 101 17 [1,4,9,0,3,12,10,7,11,16,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step438760 : Forces 13 101 16 [1,4,9,0,3,12,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step446798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418987 : Forces 13 101 15 [1,4,9,0,3,12,10,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step438760
  decide +kernel

theorem step378331 : Forces 13 101 14 [1,4,9,0,3,12,10,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step418987
  decide +kernel

theorem step305349 : Forces 13 101 13 [1,4,9,0,3,12,10,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378331
  decide +kernel

theorem step305350 : Forces 13 101 13 [1,4,9,0,3,0,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step212609 : Forces 13 101 12 [1,4,9,0,3,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step305347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305348⟩, True.intro⟩, step305349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212610 : Forces 13 101 12 [1,4,9,0,3,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step135859 : Forces 13 101 11 [1,4,9,0,3,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212607⟩, True.intro⟩, step212608⟩, True.intro⟩, True.intro⟩, step212609⟩, step212610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212611 : Forces 13 101 12 [1,4,9,0,3,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212612 : Forces 13 101 12 [1,4,9,11,3,0,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212613 : Forces 13 101 12 [1,4,9,0,3,11,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305351 : Forces 13 101 13 [1,4,9,0,3,0,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305352 : Forces 13 101 13 [1,4,9,12,3,0,11,7,10,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446801 : Forces 13 101 17 [1,4,9,0,3,12,11,7,10,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446802 : Forces 13 101 17 [1,4,9,16,3,12,11,7,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step446803 : Forces 13 101 17 [1,4,9,0,3,12,11,7,10,16,6,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step438761 : Forces 13 101 16 [1,4,9,0,3,12,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step446801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418988 : Forces 13 101 15 [1,4,9,0,3,12,11,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step438761
  decide +kernel

theorem step378332 : Forces 13 101 14 [1,4,9,0,3,12,11,7,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step418988
  decide +kernel

theorem step305353 : Forces 13 101 13 [1,4,9,0,3,12,11,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378332
  decide +kernel

theorem step305354 : Forces 13 101 13 [1,4,9,0,3,0,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step212614 : Forces 13 101 12 [1,4,9,0,3,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step305351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305352⟩, True.intro⟩, step305353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212615 : Forces 13 101 12 [1,4,9,0,3,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135860 : Forces 13 101 11 [1,4,9,0,3,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step212611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212612⟩, True.intro⟩, step212613⟩, step212614⟩, True.intro⟩, True.intro⟩, step212615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135861 : Forces 13 101 11 [1,4,9,0,3,0,0,7,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step75858 : Forces 13 101 10 [1,4,9,0,3,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step135856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135857⟩, True.intro⟩, step135858⟩, step135859⟩, True.intro⟩, step135860⟩, step135861⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
