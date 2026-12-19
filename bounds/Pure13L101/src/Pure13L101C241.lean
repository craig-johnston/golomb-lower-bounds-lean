import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25326 : Forces 13 101 9 [1,4,0,2,0,0,0,7,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25327 : Forces 13 101 9 [1,4,8,2,0,0,0,7,0,0,6,3] [] Required := by
  refine priced 1 [(1,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step25328 : Forces 13 101 9 [1,4,0,2,8,0,0,7,0,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0x32c9894154c8314418834518828c2),(527,p 0x32c96941344731439882c518828c2),(526,p 0x294a1e318c)] ?_
  decide +kernel

theorem step107955 : Forces 13 101 11 [1,4,0,2,0,8,0,7,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107956 : Forces 13 101 11 [1,4,10,2,0,8,0,7,0,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step107957 : Forces 13 101 11 [1,4,0,2,10,8,0,7,0,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step174264 : Forces 13 101 12 [1,4,0,2,0,8,10,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174265 : Forces 13 101 12 [1,4,11,2,0,8,10,7,0,0,6,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step174266 : Forces 13 101 12 [1,4,0,2,11,8,10,7,0,0,6,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step174267 : Forces 13 101 12 [1,4,0,2,0,8,10,7,11,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step174268 : Forces 13 101 12 [1,4,0,2,0,8,10,7,0,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107958 : Forces 13 101 11 [1,4,0,2,0,8,10,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step174264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174265⟩, True.intro⟩, step174266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174267⟩, step174268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174269 : Forces 13 101 12 [1,4,0,2,0,8,0,7,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174270 : Forces 13 101 12 [1,4,11,2,0,8,0,7,10,0,6,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step174271 : Forces 13 101 12 [1,4,0,2,11,8,0,7,10,0,6,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730839441c834518828c2),(172,p 0xc98a48c520990730739439c82c518828c2)] ?_
  decide +kernel

theorem step262488 : Forces 13 101 13 [1,4,0,2,0,8,11,7,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262489 : Forces 13 101 13 [1,4,12,2,0,8,11,7,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step262490 : Forces 13 101 13 [1,4,0,2,12,8,11,7,10,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step262491 : Forces 13 101 13 [1,4,0,2,0,8,11,7,10,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step174272 : Forces 13 101 12 [1,4,0,2,0,8,11,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step262488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262489⟩, True.intro⟩, step262490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174273 : Forces 13 101 12 [1,4,0,2,0,8,0,7,10,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step107959 : Forces 13 101 11 [1,4,0,2,0,8,0,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step174269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174270⟩, True.intro⟩, step174271⟩, True.intro⟩, step174272⟩, True.intro⟩, True.intro⟩, step174273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174274 : Forces 13 101 12 [1,4,0,2,0,8,0,7,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174275 : Forces 13 101 12 [1,4,11,2,0,8,0,7,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174276 : Forces 13 101 12 [1,4,0,2,11,8,0,7,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step174277 : Forces 13 101 12 [1,4,0,2,0,8,11,7,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step262492 : Forces 13 101 13 [1,4,0,2,0,8,0,7,11,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262493 : Forces 13 101 13 [1,4,12,2,0,8,0,7,11,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step353153 : Forces 13 101 14 [1,4,0,2,12,8,0,7,11,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step353154 : Forces 13 101 14 [1,4,13,2,12,8,0,7,11,10,6,3] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step353155 : Forces 13 101 14 [1,4,0,2,12,8,13,7,11,10,6,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step262494 : Forces 13 101 13 [1,4,0,2,12,8,0,7,11,10,6,3] [] Required := by
  refine splitGap ?_ step353153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262495 : Forces 13 101 13 [1,4,0,2,0,8,12,7,11,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174278 : Forces 13 101 12 [1,4,0,2,0,8,0,7,11,10,6,3] [] Required := by
  refine splitGap ?_ step262492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262493⟩, True.intro⟩, step262494⟩, True.intro⟩, step262495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107960 : Forces 13 101 11 [1,4,0,2,0,8,0,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step174274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174275⟩, True.intro⟩, step174276⟩, True.intro⟩, step174277⟩, True.intro⟩, step174278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56090 : Forces 13 101 10 [1,4,0,2,0,8,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step107955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107956⟩, True.intro⟩, step107957⟩, True.intro⟩, step107958⟩, True.intro⟩, step107959⟩, step107960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25329 : Forces 13 101 9 [1,4,0,2,0,8,0,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56090
  decide +kernel

theorem step107961 : Forces 13 101 11 [1,4,0,2,0,0,8,7,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107962 : Forces 13 101 11 [1,4,10,2,0,0,8,7,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step174279 : Forces 13 101 12 [1,4,0,2,10,0,8,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step174280 : Forces 13 101 12 [1,4,11,2,10,0,8,7,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step174281 : Forces 13 101 12 [1,4,0,2,10,11,8,7,0,0,6,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step174282 : Forces 13 101 12 [1,4,0,2,10,0,8,7,11,0,6,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step353156 : Forces 13 101 14 [1,4,0,2,10,0,8,7,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353157 : Forces 13 101 14 [1,4,13,2,10,0,8,7,0,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step405938 : Forces 13 101 15 [1,4,0,2,10,13,8,7,0,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405939 : Forces 13 101 15 [1,4,14,2,10,13,8,7,0,11,6,3] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step405940 : Forces 13 101 15 [1,4,0,2,10,13,8,7,14,11,6,3] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step353158 : Forces 13 101 14 [1,4,0,2,10,13,8,7,0,11,6,3] [] Required := by
  refine splitGap ?_ step405938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353159 : Forces 13 101 14 [1,4,0,2,10,0,8,7,13,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262496 : Forces 13 101 13 [1,4,0,2,10,0,8,7,0,11,6,3] [] Required := by
  refine splitGap ?_ step353156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353157⟩, True.intro⟩, True.intro⟩, step353158⟩, True.intro⟩, True.intro⟩, step353159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174283 : Forces 13 101 12 [1,4,0,2,10,0,8,7,0,11,6,3] [] Required := by
  refine advance 3 5 ?_ step262496
  decide +kernel

theorem step107963 : Forces 13 101 11 [1,4,0,2,10,0,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step174279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174280⟩, True.intro⟩, True.intro⟩, step174281⟩, True.intro⟩, True.intro⟩, step174282⟩, step174283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174284 : Forces 13 101 12 [1,4,0,2,0,10,8,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174285 : Forces 13 101 12 [1,4,11,2,0,10,8,7,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step262497 : Forces 13 101 13 [1,4,0,2,11,10,8,7,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262498 : Forces 13 101 13 [1,4,12,2,11,10,8,7,0,0,6,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step262499 : Forces 13 101 13 [1,4,0,2,11,10,8,7,12,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step262500 : Forces 13 101 13 [1,4,0,2,11,10,8,7,0,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step174286 : Forces 13 101 12 [1,4,0,2,11,10,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step262497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262499⟩, step262500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174287 : Forces 13 101 12 [1,4,0,2,0,10,8,7,11,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step262501 : Forces 13 101 13 [1,4,0,2,0,10,8,7,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262502 : Forces 13 101 13 [1,4,12,2,0,10,8,7,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step353160 : Forces 13 101 14 [1,4,0,2,12,10,8,7,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step353161 : Forces 13 101 14 [1,4,13,2,12,10,8,7,0,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step353162 : Forces 13 101 14 [1,4,0,2,12,10,8,7,13,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262503 : Forces 13 101 13 [1,4,0,2,12,10,8,7,0,11,6,3] [] Required := by
  refine splitGap ?_ step353160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353163 : Forces 13 101 14 [1,4,0,2,0,10,8,7,12,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353164 : Forces 13 101 14 [1,4,13,2,0,10,8,7,12,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step353165 : Forces 13 101 14 [1,4,0,2,13,10,8,7,12,11,6,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step262504 : Forces 13 101 13 [1,4,0,2,0,10,8,7,12,11,6,3] [] Required := by
  refine splitGap ?_ step353163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353164⟩, True.intro⟩, step353165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174288 : Forces 13 101 12 [1,4,0,2,0,10,8,7,0,11,6,3] [] Required := by
  refine splitGap ?_ step262501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262502⟩, True.intro⟩, step262503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107964 : Forces 13 101 11 [1,4,0,2,0,10,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step174284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174285⟩, True.intro⟩, step174286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174287⟩, step174288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174289 : Forces 13 101 12 [1,4,0,2,0,0,8,7,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174290 : Forces 13 101 12 [1,4,11,2,0,0,8,7,10,0,6,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step174291 : Forces 13 101 12 [1,4,0,2,11,0,8,7,10,0,6,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262505 : Forces 13 101 13 [1,4,0,2,0,11,8,7,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262506 : Forces 13 101 13 [1,4,12,2,0,11,8,7,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step262507 : Forces 13 101 13 [1,4,0,2,12,11,8,7,10,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step262508 : Forces 13 101 13 [1,4,0,2,0,11,8,7,10,12,6,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174292 : Forces 13 101 12 [1,4,0,2,0,11,8,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step262505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262506⟩, True.intro⟩, step262507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174293 : Forces 13 101 12 [1,4,0,2,0,0,8,7,10,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step107965 : Forces 13 101 11 [1,4,0,2,0,0,8,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step174289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174290⟩, True.intro⟩, step174291⟩, step174292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174294 : Forces 13 101 12 [1,4,0,2,0,0,8,7,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174295 : Forces 13 101 12 [1,4,11,2,0,0,8,7,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step262509 : Forces 13 101 13 [1,4,0,2,11,0,8,7,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step262510 : Forces 13 101 13 [1,4,12,2,11,0,8,7,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step405941 : Forces 13 101 15 [1,4,0,2,11,12,8,7,0,10,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405942 : Forces 13 101 15 [1,4,14,2,11,12,8,7,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step405943 : Forces 13 101 15 [1,4,0,2,11,12,8,7,14,10,6,3] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step353166 : Forces 13 101 14 [1,4,0,2,11,12,8,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step405941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262511 : Forces 13 101 13 [1,4,0,2,11,12,8,7,0,10,6,3] [] Required := by
  refine advance 3 5 ?_ step353166
  decide +kernel

theorem step262512 : Forces 13 101 13 [1,4,0,2,11,0,8,7,12,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step174296 : Forces 13 101 12 [1,4,0,2,11,0,8,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step262509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262510⟩, True.intro⟩, True.intro⟩, step262511⟩, True.intro⟩, True.intro⟩, step262512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174297 : Forces 13 101 12 [1,4,0,2,0,11,8,7,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174298 : Forces 13 101 12 [1,4,0,2,0,0,8,7,11,10,6,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step107966 : Forces 13 101 11 [1,4,0,2,0,0,8,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step174294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174295⟩, True.intro⟩, step174296⟩, step174297⟩, True.intro⟩, True.intro⟩, step174298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56091 : Forces 13 101 10 [1,4,0,2,0,0,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step107961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107962⟩, True.intro⟩, step107963⟩, step107964⟩, True.intro⟩, True.intro⟩, step107965⟩, step107966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25330 : Forces 13 101 9 [1,4,0,2,0,0,8,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56091
  decide +kernel

theorem step107967 : Forces 13 101 11 [1,4,0,2,0,0,0,7,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step107968 : Forces 13 101 11 [1,4,10,2,0,0,0,7,8,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step107969 : Forces 13 101 11 [1,4,0,2,10,0,0,7,8,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step174299 : Forces 13 101 12 [1,4,0,2,0,10,0,7,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174300 : Forces 13 101 12 [1,4,11,2,0,10,0,7,8,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step174301 : Forces 13 101 12 [1,4,0,2,11,10,0,7,8,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262513 : Forces 13 101 13 [1,4,0,2,0,10,11,7,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262514 : Forces 13 101 13 [1,4,12,2,0,10,11,7,8,0,6,3] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262515 : Forces 13 101 13 [1,4,0,2,12,10,11,7,8,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262516 : Forces 13 101 13 [1,4,0,2,0,10,11,7,8,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step174302 : Forces 13 101 12 [1,4,0,2,0,10,11,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step262513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262514⟩, True.intro⟩, step262515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174303 : Forces 13 101 12 [1,4,0,2,0,10,0,7,8,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107970 : Forces 13 101 11 [1,4,0,2,0,10,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step174299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174300⟩, True.intro⟩, step174301⟩, True.intro⟩, step174302⟩, True.intro⟩, True.intro⟩, step174303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174304 : Forces 13 101 12 [1,4,0,2,0,0,10,7,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174305 : Forces 13 101 12 [1,4,11,2,0,0,10,7,8,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step174306 : Forces 13 101 12 [1,4,0,2,11,0,10,7,8,0,6,3] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262517 : Forces 13 101 13 [1,4,0,2,0,11,10,7,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262518 : Forces 13 101 13 [1,4,12,2,0,11,10,7,8,0,6,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262519 : Forces 13 101 13 [1,4,0,2,12,11,10,7,8,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step262520 : Forces 13 101 13 [1,4,0,2,0,11,10,7,8,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step174307 : Forces 13 101 12 [1,4,0,2,0,11,10,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step262517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262518⟩, True.intro⟩, step262519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174308 : Forces 13 101 12 [1,4,0,2,0,0,10,7,8,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step107971 : Forces 13 101 11 [1,4,0,2,0,0,10,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step174304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174305⟩, True.intro⟩, step174306⟩, step174307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107972 : Forces 13 101 11 [1,4,0,2,0,0,0,7,8,10,6,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step56092 : Forces 13 101 10 [1,4,0,2,0,0,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step107967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107968⟩, True.intro⟩, step107969⟩, step107970⟩, step107971⟩, True.intro⟩, True.intro⟩, step107972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25331 : Forces 13 101 9 [1,4,0,2,0,0,0,7,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56092
  decide +kernel

theorem step107973 : Forces 13 101 11 [1,4,0,2,0,0,0,7,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step107974 : Forces 13 101 11 [1,4,10,2,0,0,0,7,0,8,6,3] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step174309 : Forces 13 101 12 [1,4,0,2,10,0,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step174310 : Forces 13 101 12 [1,4,11,2,10,0,0,7,0,8,6,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step353167 : Forces 13 101 14 [1,4,0,2,10,11,0,7,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step353168 : Forces 13 101 14 [1,4,13,2,10,11,0,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433008 : Forces 13 101 16 [1,4,0,2,10,11,13,7,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433009 : Forces 13 101 16 [1,4,15,2,10,11,13,7,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step433010 : Forces 13 101 16 [1,4,0,2,10,11,13,7,15,8,6,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step405944 : Forces 13 101 15 [1,4,0,2,10,11,13,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step433008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353169 : Forces 13 101 14 [1,4,0,2,10,11,13,7,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step405944
  decide +kernel

theorem step353170 : Forces 13 101 14 [1,4,0,2,10,11,0,7,13,8,6,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step262521 : Forces 13 101 13 [1,4,0,2,10,11,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step353167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353169⟩, True.intro⟩, step353170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174311 : Forces 13 101 12 [1,4,0,2,10,11,0,7,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step262521
  decide +kernel

theorem step353171 : Forces 13 101 14 [1,4,0,2,10,0,11,7,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353172 : Forces 13 101 14 [1,4,13,2,10,0,11,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433011 : Forces 13 101 16 [1,4,0,2,10,13,11,7,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433012 : Forces 13 101 16 [1,4,15,2,10,13,11,7,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step433013 : Forces 13 101 16 [1,4,0,2,10,13,11,7,15,8,6,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step405945 : Forces 13 101 15 [1,4,0,2,10,13,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step433011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353173 : Forces 13 101 14 [1,4,0,2,10,13,11,7,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step405945
  decide +kernel

theorem step353174 : Forces 13 101 14 [1,4,0,2,10,0,11,7,13,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step262522 : Forces 13 101 13 [1,4,0,2,10,0,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step353171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353172⟩, True.intro⟩, True.intro⟩, step353173⟩, True.intro⟩, True.intro⟩, step353174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174312 : Forces 13 101 12 [1,4,0,2,10,0,11,7,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step262522
  decide +kernel

theorem step174313 : Forces 13 101 12 [1,4,0,2,10,0,0,7,11,8,6,3] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step107975 : Forces 13 101 11 [1,4,0,2,10,0,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step174309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174310⟩, True.intro⟩, True.intro⟩, step174311⟩, step174312⟩, True.intro⟩, step174313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174314 : Forces 13 101 12 [1,4,0,2,0,10,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174315 : Forces 13 101 12 [1,4,11,2,0,10,0,7,0,8,6,3] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step262523 : Forces 13 101 13 [1,4,0,2,11,10,0,7,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step262524 : Forces 13 101 13 [1,4,12,2,11,10,0,7,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step433014 : Forces 13 101 16 [1,4,0,2,11,10,12,7,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433015 : Forces 13 101 16 [1,4,15,2,11,10,12,7,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step433016 : Forces 13 101 16 [1,4,0,2,11,10,12,7,15,8,6,3] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step405946 : Forces 13 101 15 [1,4,0,2,11,10,12,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step433014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353175 : Forces 13 101 14 [1,4,0,2,11,10,12,7,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step405946
  decide +kernel

theorem step262525 : Forces 13 101 13 [1,4,0,2,11,10,12,7,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step353175
  decide +kernel

theorem step262526 : Forces 13 101 13 [1,4,0,2,11,10,0,7,12,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x990730739439c82c518828c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step174316 : Forces 13 101 12 [1,4,0,2,11,10,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step262523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262525⟩, True.intro⟩, step262526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262527 : Forces 13 101 13 [1,4,0,2,0,10,11,7,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262528 : Forces 13 101 13 [1,4,12,2,0,10,11,7,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262529 : Forces 13 101 13 [1,4,0,2,12,10,11,7,0,8,6,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353176 : Forces 13 101 14 [1,4,0,2,0,10,11,7,12,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353177 : Forces 13 101 14 [1,4,13,2,0,10,11,7,12,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step353178 : Forces 13 101 14 [1,4,0,2,13,10,11,7,12,8,6,3] [] Required := by
  refine collision 3 7 7 12 36 ?_
  decide +kernel

theorem step262530 : Forces 13 101 13 [1,4,0,2,0,10,11,7,12,8,6,3] [] Required := by
  refine splitGap ?_ step353176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353177⟩, True.intro⟩, step353178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174317 : Forces 13 101 12 [1,4,0,2,0,10,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step262527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262528⟩, True.intro⟩, step262529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174318 : Forces 13 101 12 [1,4,0,2,0,10,0,7,11,8,6,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107976 : Forces 13 101 11 [1,4,0,2,0,10,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step174314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174315⟩, True.intro⟩, step174316⟩, True.intro⟩, step174317⟩, True.intro⟩, step174318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107977 : Forces 13 101 11 [1,4,0,2,0,0,10,7,0,8,6,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step107978 : Forces 13 101 11 [1,4,0,2,0,0,0,7,10,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56093 : Forces 13 101 10 [1,4,0,2,0,0,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step107973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107974⟩, True.intro⟩, step107975⟩, step107976⟩, step107977⟩, True.intro⟩, step107978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25332 : Forces 13 101 9 [1,4,0,2,0,0,0,7,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56093
  decide +kernel

theorem step11439 : Forces 13 101 8 [1,4,0,2,0,0,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step25326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25327⟩, True.intro⟩, step25328⟩, step25329⟩, step25330⟩, True.intro⟩, step25331⟩, step25332⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
