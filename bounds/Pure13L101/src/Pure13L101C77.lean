import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22949 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22950 : Forces 13 101 9 [1,2,8,0,0,0,7,6,0,0,4,5] [] Required := by
  refine priced 10001 [(571,p 0x195494a079a58841842082102),(572,p 0x194c94a079a58841842082102),(286,p 0x194c94a079658841842082102),(1142,p 0x194c94a07962908),(572,p 0x194c94a06962108),(3143,p 0x25291a294a)] ?_
  decide +kernel

theorem step102080 : Forces 13 101 11 [1,2,0,8,0,0,7,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102081 : Forces 13 101 11 [1,2,10,8,0,0,7,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step168037 : Forces 13 101 12 [1,2,0,8,10,0,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168038 : Forces 13 101 12 [1,2,11,8,10,0,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step168039 : Forces 13 101 12 [1,2,0,8,10,11,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255299 : Forces 13 101 13 [1,2,0,8,10,0,7,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255300 : Forces 13 101 13 [1,2,12,8,10,0,7,6,11,0,4,5] [] Required := by
  refine priced 9999 [(833,p 0x64c52462904c83143988),(834,p 0x314a1e318a)] ?_
  decide +kernel

theorem step404369 : Forces 13 101 15 [1,2,0,8,10,12,7,6,11,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404370 : Forces 13 101 15 [1,2,14,8,10,12,7,6,11,0,4,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step404371 : Forces 13 101 15 [1,2,0,8,10,12,7,6,11,14,4,5] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step349991 : Forces 13 101 14 [1,2,0,8,10,12,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step404369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255301 : Forces 13 101 13 [1,2,0,8,10,12,7,6,11,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349991
  decide +kernel

theorem step255302 : Forces 13 101 13 [1,2,0,8,10,0,7,6,11,12,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168040 : Forces 13 101 12 [1,2,0,8,10,0,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255300⟩, True.intro⟩, True.intro⟩, step255301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255303 : Forces 13 101 13 [1,2,0,8,10,0,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255304 : Forces 13 101 13 [1,2,12,8,10,0,7,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step404372 : Forces 13 101 15 [1,2,0,8,10,12,7,6,0,11,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404373 : Forces 13 101 15 [1,2,14,8,10,12,7,6,0,11,4,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step404374 : Forces 13 101 15 [1,2,0,8,10,12,7,6,14,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step349992 : Forces 13 101 14 [1,2,0,8,10,12,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step404372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255305 : Forces 13 101 13 [1,2,0,8,10,12,7,6,0,11,4,5] [] Required := by
  refine advance 6 8 ?_ step349992
  decide +kernel

theorem step255306 : Forces 13 101 13 [1,2,0,8,10,0,7,6,12,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step168041 : Forces 13 101 12 [1,2,0,8,10,0,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255304⟩, True.intro⟩, True.intro⟩, step255305⟩, True.intro⟩, True.intro⟩, step255306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102082 : Forces 13 101 11 [1,2,0,8,10,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168038⟩, True.intro⟩, True.intro⟩, step168039⟩, True.intro⟩, True.intro⟩, step168040⟩, step168041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168042 : Forces 13 101 12 [1,2,0,8,0,10,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168043 : Forces 13 101 12 [1,2,11,8,0,10,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step255307 : Forces 13 101 13 [1,2,0,8,11,10,7,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255308 : Forces 13 101 13 [1,2,12,8,11,10,7,6,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step404375 : Forces 13 101 15 [1,2,0,8,11,10,7,6,12,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404376 : Forces 13 101 15 [1,2,14,8,11,10,7,6,12,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step404377 : Forces 13 101 15 [1,2,0,8,11,10,7,6,12,14,4,5] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step349993 : Forces 13 101 14 [1,2,0,8,11,10,7,6,12,0,4,5] [] Required := by
  refine splitGap ?_ step404375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255309 : Forces 13 101 13 [1,2,0,8,11,10,7,6,12,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349993
  decide +kernel

theorem step255310 : Forces 13 101 13 [1,2,0,8,11,10,7,6,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step168044 : Forces 13 101 12 [1,2,0,8,11,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255309⟩, step255310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168045 : Forces 13 101 12 [1,2,0,8,0,10,7,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step255311 : Forces 13 101 13 [1,2,0,8,0,10,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255312 : Forces 13 101 13 [1,2,12,8,0,10,7,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step255313 : Forces 13 101 13 [1,2,0,8,12,10,7,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step255314 : Forces 13 101 13 [1,2,0,8,0,10,7,6,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step168046 : Forces 13 101 12 [1,2,0,8,0,10,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255312⟩, True.intro⟩, step255313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102083 : Forces 13 101 11 [1,2,0,8,0,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168043⟩, True.intro⟩, step168044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168045⟩, step168046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168047 : Forces 13 101 12 [1,2,0,8,0,0,7,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168048 : Forces 13 101 12 [1,2,11,8,0,0,7,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step255315 : Forces 13 101 13 [1,2,0,8,11,0,7,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255316 : Forces 13 101 13 [1,2,12,8,11,0,7,6,10,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step255317 : Forces 13 101 13 [1,2,0,8,11,12,7,6,10,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step255318 : Forces 13 101 13 [1,2,0,8,11,0,7,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168049 : Forces 13 101 12 [1,2,0,8,11,0,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255316⟩, True.intro⟩, True.intro⟩, step255317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255319 : Forces 13 101 13 [1,2,0,8,0,11,7,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255320 : Forces 13 101 13 [1,2,12,8,0,11,7,6,10,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step255321 : Forces 13 101 13 [1,2,0,8,12,11,7,6,10,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step255322 : Forces 13 101 13 [1,2,0,8,0,11,7,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168050 : Forces 13 101 12 [1,2,0,8,0,11,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255320⟩, True.intro⟩, step255321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168051 : Forces 13 101 12 [1,2,0,8,0,0,7,6,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102084 : Forces 13 101 11 [1,2,0,8,0,0,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step168047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168048⟩, True.intro⟩, step168049⟩, step168050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168052 : Forces 13 101 12 [1,2,0,8,0,0,7,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step168053 : Forces 13 101 12 [1,2,11,8,0,0,7,6,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step168054 : Forces 13 101 12 [1,2,0,8,11,0,7,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step255323 : Forces 13 101 13 [1,2,0,8,0,11,7,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255324 : Forces 13 101 13 [1,2,12,8,0,11,7,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step432400 : Forces 13 101 16 [1,2,0,8,12,11,7,6,0,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432401 : Forces 13 101 16 [1,2,15,8,12,11,7,6,0,10,4,5] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step432402 : Forces 13 101 16 [1,2,0,8,12,11,7,6,15,10,4,5] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step404378 : Forces 13 101 15 [1,2,0,8,12,11,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step432400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349994 : Forces 13 101 14 [1,2,0,8,12,11,7,6,0,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404378
  decide +kernel

theorem step255325 : Forces 13 101 13 [1,2,0,8,12,11,7,6,0,10,4,5] [] Required := by
  refine advance 6 8 ?_ step349994
  decide +kernel

theorem step255326 : Forces 13 101 13 [1,2,0,8,0,11,7,6,12,10,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step168055 : Forces 13 101 12 [1,2,0,8,0,11,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255324⟩, True.intro⟩, step255325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168056 : Forces 13 101 12 [1,2,0,8,0,0,7,6,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102085 : Forces 13 101 11 [1,2,0,8,0,0,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step168052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168053⟩, True.intro⟩, step168054⟩, step168055⟩, True.intro⟩, True.intro⟩, step168056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51345 : Forces 13 101 10 [1,2,0,8,0,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102081⟩, True.intro⟩, step102082⟩, step102083⟩, True.intro⟩, True.intro⟩, step102084⟩, step102085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22951 : Forces 13 101 9 [1,2,0,8,0,0,7,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51345
  decide +kernel

theorem step102086 : Forces 13 101 11 [1,2,0,0,8,0,7,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step102087 : Forces 13 101 11 [1,2,10,0,8,0,7,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step168057 : Forces 13 101 12 [1,2,0,10,8,0,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168058 : Forces 13 101 12 [1,2,11,10,8,0,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step168059 : Forces 13 101 12 [1,2,0,10,8,11,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255327 : Forces 13 101 13 [1,2,0,10,8,0,7,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255328 : Forces 13 101 13 [1,2,12,10,8,0,7,6,11,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step255329 : Forces 13 101 13 [1,2,0,10,8,12,7,6,11,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255330 : Forces 13 101 13 [1,2,0,10,8,0,7,6,11,12,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168060 : Forces 13 101 12 [1,2,0,10,8,0,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255328⟩, True.intro⟩, True.intro⟩, step255329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255331 : Forces 13 101 13 [1,2,0,10,8,0,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255332 : Forces 13 101 13 [1,2,12,10,8,0,7,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step255333 : Forces 13 101 13 [1,2,0,10,8,12,7,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step255334 : Forces 13 101 13 [1,2,0,10,8,0,7,6,12,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step168061 : Forces 13 101 12 [1,2,0,10,8,0,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255332⟩, True.intro⟩, True.intro⟩, step255333⟩, True.intro⟩, True.intro⟩, step255334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102088 : Forces 13 101 11 [1,2,0,10,8,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168058⟩, True.intro⟩, True.intro⟩, step168059⟩, True.intro⟩, True.intro⟩, step168060⟩, step168061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168062 : Forces 13 101 12 [1,2,0,0,8,10,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step168063 : Forces 13 101 12 [1,2,11,0,8,10,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step255335 : Forces 13 101 13 [1,2,0,11,8,10,7,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255336 : Forces 13 101 13 [1,2,12,11,8,10,7,6,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step255337 : Forces 13 101 13 [1,2,0,11,8,10,7,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step404379 : Forces 13 101 15 [1,2,0,11,8,10,7,6,0,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404380 : Forces 13 101 15 [1,2,14,11,8,10,7,6,0,12,4,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404381 : Forces 13 101 15 [1,2,0,11,8,10,7,6,14,12,4,5] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step349995 : Forces 13 101 14 [1,2,0,11,8,10,7,6,0,12,4,5] [] Required := by
  refine splitGap ?_ step404379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255338 : Forces 13 101 13 [1,2,0,11,8,10,7,6,0,12,4,5] [] Required := by
  refine advance 6 8 ?_ step349995
  decide +kernel

theorem step168064 : Forces 13 101 12 [1,2,0,11,8,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255337⟩, step255338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168065 : Forces 13 101 12 [1,2,0,0,8,10,7,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step255339 : Forces 13 101 13 [1,2,0,0,8,10,7,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step255340 : Forces 13 101 13 [1,2,12,0,8,10,7,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step255341 : Forces 13 101 13 [1,2,0,12,8,10,7,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step255342 : Forces 13 101 13 [1,2,0,0,8,10,7,6,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step168066 : Forces 13 101 12 [1,2,0,0,8,10,7,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255340⟩, step255341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102089 : Forces 13 101 11 [1,2,0,0,8,10,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168063⟩, step168064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168065⟩, step168066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168067 : Forces 13 101 12 [1,2,0,0,8,0,7,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step168068 : Forces 13 101 12 [1,2,11,0,8,0,7,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step255343 : Forces 13 101 13 [1,2,0,11,8,0,7,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255344 : Forces 13 101 13 [1,2,12,11,8,0,7,6,10,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step255345 : Forces 13 101 13 [1,2,0,11,8,12,7,6,10,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255346 : Forces 13 101 13 [1,2,0,11,8,0,7,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168069 : Forces 13 101 12 [1,2,0,11,8,0,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255344⟩, True.intro⟩, True.intro⟩, step255345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255347 : Forces 13 101 13 [1,2,0,0,8,11,7,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255348 : Forces 13 101 13 [1,2,12,0,8,11,7,6,10,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step255349 : Forces 13 101 13 [1,2,0,12,8,11,7,6,10,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255350 : Forces 13 101 13 [1,2,0,0,8,11,7,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168070 : Forces 13 101 12 [1,2,0,0,8,11,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255348⟩, step255349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168071 : Forces 13 101 12 [1,2,0,0,8,0,7,6,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step102090 : Forces 13 101 11 [1,2,0,0,8,0,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step168067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168068⟩, step168069⟩, True.intro⟩, step168070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168072 : Forces 13 101 12 [1,2,0,0,8,0,7,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step168073 : Forces 13 101 12 [1,2,11,0,8,0,7,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step168074 : Forces 13 101 12 [1,2,0,11,8,0,7,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step168075 : Forces 13 101 12 [1,2,0,0,8,11,7,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step168076 : Forces 13 101 12 [1,2,0,0,8,0,7,6,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step102091 : Forces 13 101 11 [1,2,0,0,8,0,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step168072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168073⟩, step168074⟩, True.intro⟩, step168075⟩, True.intro⟩, True.intro⟩, step168076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51346 : Forces 13 101 10 [1,2,0,0,8,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102087⟩, step102088⟩, True.intro⟩, step102089⟩, True.intro⟩, True.intro⟩, step102090⟩, step102091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22952 : Forces 13 101 9 [1,2,0,0,8,0,7,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51346
  decide +kernel

theorem step102092 : Forces 13 101 11 [1,2,0,0,0,8,7,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step102093 : Forces 13 101 11 [1,2,10,0,0,8,7,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step168077 : Forces 13 101 12 [1,2,0,10,0,8,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168078 : Forces 13 101 12 [1,2,11,10,0,8,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step168079 : Forces 13 101 12 [1,2,0,10,11,8,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step255351 : Forces 13 101 13 [1,2,0,10,0,8,7,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255352 : Forces 13 101 13 [1,2,12,10,0,8,7,6,11,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step404382 : Forces 13 101 15 [1,2,0,10,12,8,7,6,11,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404383 : Forces 13 101 15 [1,2,14,10,12,8,7,6,11,0,4,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step404384 : Forces 13 101 15 [1,2,0,10,12,8,7,6,11,14,4,5] [] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step349996 : Forces 13 101 14 [1,2,0,10,12,8,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step404382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255353 : Forces 13 101 13 [1,2,0,10,12,8,7,6,11,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349996
  decide +kernel

theorem step255354 : Forces 13 101 13 [1,2,0,10,0,8,7,6,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step168080 : Forces 13 101 12 [1,2,0,10,0,8,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255352⟩, True.intro⟩, step255353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168081 : Forces 13 101 12 [1,2,0,10,0,8,7,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102094 : Forces 13 101 11 [1,2,0,10,0,8,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168078⟩, True.intro⟩, step168079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168080⟩, step168081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168082 : Forces 13 101 12 [1,2,0,0,10,8,7,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step168083 : Forces 13 101 12 [1,2,11,0,10,8,7,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step168084 : Forces 13 101 12 [1,2,0,11,10,8,7,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step255355 : Forces 13 101 13 [1,2,0,0,10,8,7,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255356 : Forces 13 101 13 [1,2,12,0,10,8,7,6,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step404385 : Forces 13 101 15 [1,2,0,12,10,8,7,6,11,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404386 : Forces 13 101 15 [1,2,14,12,10,8,7,6,11,0,4,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step404387 : Forces 13 101 15 [1,2,0,12,10,8,7,6,11,14,4,5] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step349997 : Forces 13 101 14 [1,2,0,12,10,8,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step404385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255357 : Forces 13 101 13 [1,2,0,12,10,8,7,6,11,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349997
  decide +kernel

theorem step255358 : Forces 13 101 13 [1,2,0,0,10,8,7,6,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step168085 : Forces 13 101 12 [1,2,0,0,10,8,7,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255356⟩, step255357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168086 : Forces 13 101 12 [1,2,0,0,10,8,7,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102095 : Forces 13 101 11 [1,2,0,0,10,8,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168083⟩, step168084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168085⟩, step168086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168087 : Forces 13 101 12 [1,2,0,0,0,8,7,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168088 : Forces 13 101 12 [1,2,11,0,0,8,7,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step255359 : Forces 13 101 13 [1,2,0,11,0,8,7,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255360 : Forces 13 101 13 [1,2,12,11,0,8,7,6,10,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step255361 : Forces 13 101 13 [1,2,0,11,12,8,7,6,10,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255362 : Forces 13 101 13 [1,2,0,11,0,8,7,6,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step168089 : Forces 13 101 12 [1,2,0,11,0,8,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255360⟩, True.intro⟩, step255361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255363 : Forces 13 101 13 [1,2,0,0,11,8,7,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255364 : Forces 13 101 13 [1,2,12,0,11,8,7,6,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step255365 : Forces 13 101 13 [1,2,0,12,11,8,7,6,10,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255366 : Forces 13 101 13 [1,2,0,0,11,8,7,6,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step168090 : Forces 13 101 12 [1,2,0,0,11,8,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255364⟩, step255365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168091 : Forces 13 101 12 [1,2,0,0,0,8,7,6,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102096 : Forces 13 101 11 [1,2,0,0,0,8,7,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step168087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168088⟩, step168089⟩, step168090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168092 : Forces 13 101 12 [1,2,0,0,0,8,7,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step168093 : Forces 13 101 12 [1,2,11,0,0,8,7,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step255367 : Forces 13 101 13 [1,2,0,11,0,8,7,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255368 : Forces 13 101 13 [1,2,12,11,0,8,7,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step444566 : Forces 13 101 17 [1,2,0,11,12,8,7,6,0,10,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444567 : Forces 13 101 17 [1,2,16,11,12,8,7,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step449280 : Forces 13 101 18 [1,2,0,11,12,8,7,6,16,10,4,5] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449281 : Forces 13 101 18 [1,2,17,11,12,8,7,6,16,10,4,5] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step444568 : Forces 13 101 17 [1,2,0,11,12,8,7,6,16,10,4,5] [] Required := by
  refine splitGap ?_ step449280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432403 : Forces 13 101 16 [1,2,0,11,12,8,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step444566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404388 : Forces 13 101 15 [1,2,0,11,12,8,7,6,0,10,4,5] [] Required := by
  refine advance 5 7 ?_ step432403
  decide +kernel

theorem step349998 : Forces 13 101 14 [1,2,0,11,12,8,7,6,0,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404388
  decide +kernel

theorem step255369 : Forces 13 101 13 [1,2,0,11,12,8,7,6,0,10,4,5] [] Required := by
  refine advance 6 8 ?_ step349998
  decide +kernel

theorem step255370 : Forces 13 101 13 [1,2,0,11,0,8,7,6,12,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step168094 : Forces 13 101 12 [1,2,0,11,0,8,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255368⟩, True.intro⟩, step255369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168095 : Forces 13 101 12 [1,2,0,0,11,8,7,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step168096 : Forces 13 101 12 [1,2,0,0,0,8,7,6,11,10,4,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step102097 : Forces 13 101 11 [1,2,0,0,0,8,7,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step168092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168093⟩, step168094⟩, step168095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51347 : Forces 13 101 10 [1,2,0,0,0,8,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102093⟩, step102094⟩, step102095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102096⟩, step102097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22953 : Forces 13 101 9 [1,2,0,0,0,8,7,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51347
  decide +kernel

theorem step102098 : Forces 13 101 11 [1,2,0,0,0,0,7,6,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step102099 : Forces 13 101 11 [1,2,10,0,0,0,7,6,8,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step168097 : Forces 13 101 12 [1,2,0,10,0,0,7,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168098 : Forces 13 101 12 [1,2,11,10,0,0,7,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step168099 : Forces 13 101 12 [1,2,0,10,11,0,7,6,8,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step255371 : Forces 13 101 13 [1,2,0,10,0,11,7,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255372 : Forces 13 101 13 [1,2,12,10,0,11,7,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255373 : Forces 13 101 13 [1,2,0,10,12,11,7,6,8,0,4,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step255374 : Forces 13 101 13 [1,2,0,10,0,11,7,6,8,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168100 : Forces 13 101 12 [1,2,0,10,0,11,7,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255372⟩, True.intro⟩, step255373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168101 : Forces 13 101 12 [1,2,0,10,0,0,7,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102100 : Forces 13 101 11 [1,2,0,10,0,0,7,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step168097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168098⟩, True.intro⟩, step168099⟩, step168100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102101 : Forces 13 101 11 [1,2,0,0,10,0,7,6,8,0,4,5] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step168102 : Forces 13 101 12 [1,2,0,0,0,10,7,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168103 : Forces 13 101 12 [1,2,11,0,0,10,7,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255375 : Forces 13 101 13 [1,2,0,11,0,10,7,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255376 : Forces 13 101 13 [1,2,12,11,0,10,7,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255377 : Forces 13 101 13 [1,2,0,11,12,10,7,6,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step255378 : Forces 13 101 13 [1,2,0,11,0,10,7,6,8,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168104 : Forces 13 101 12 [1,2,0,11,0,10,7,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255376⟩, True.intro⟩, step255377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168105 : Forces 13 101 12 [1,2,0,0,11,10,7,6,8,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step168106 : Forces 13 101 12 [1,2,0,0,0,10,7,6,8,11,4,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step102102 : Forces 13 101 11 [1,2,0,0,0,10,7,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step168102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168103⟩, step168104⟩, step168105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102103 : Forces 13 101 11 [1,2,0,0,0,0,7,6,8,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51348 : Forces 13 101 10 [1,2,0,0,0,0,7,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step102098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102099⟩, step102100⟩, step102101⟩, step102102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22954 : Forces 13 101 9 [1,2,0,0,0,0,7,6,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51348
  decide +kernel

theorem step102104 : Forces 13 101 11 [1,2,0,0,0,0,7,6,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step102105 : Forces 13 101 11 [1,2,10,0,0,0,7,6,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step168107 : Forces 13 101 12 [1,2,0,10,0,0,7,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step168108 : Forces 13 101 12 [1,2,11,10,0,0,7,6,0,8,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step404389 : Forces 13 101 15 [1,2,0,10,11,0,7,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step404390 : Forces 13 101 15 [1,2,14,10,11,0,7,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404391 : Forces 13 101 15 [1,2,0,10,11,14,7,6,0,8,4,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step404392 : Forces 13 101 15 [1,2,0,10,11,0,7,6,14,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349999 : Forces 13 101 14 [1,2,0,10,11,0,7,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404390⟩, True.intro⟩, True.intro⟩, step404391⟩, True.intro⟩, True.intro⟩, step404392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255379 : Forces 13 101 13 [1,2,0,10,11,0,7,6,0,8,4,5] [] Required := by
  refine advance 6 8 ?_ step349999
  decide +kernel

theorem step168109 : Forces 13 101 12 [1,2,0,10,11,0,7,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255379
  decide +kernel

theorem step404393 : Forces 13 101 15 [1,2,0,10,0,11,7,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404394 : Forces 13 101 15 [1,2,14,10,0,11,7,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404395 : Forces 13 101 15 [1,2,0,10,14,11,7,6,0,8,4,5] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step404396 : Forces 13 101 15 [1,2,0,10,0,11,7,6,14,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350000 : Forces 13 101 14 [1,2,0,10,0,11,7,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404394⟩, True.intro⟩, step404395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255380 : Forces 13 101 13 [1,2,0,10,0,11,7,6,0,8,4,5] [] Required := by
  refine advance 6 8 ?_ step350000
  decide +kernel

theorem step168110 : Forces 13 101 12 [1,2,0,10,0,11,7,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255380
  decide +kernel

theorem step168111 : Forces 13 101 12 [1,2,0,10,0,0,7,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step102106 : Forces 13 101 11 [1,2,0,10,0,0,7,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step168107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168108⟩, True.intro⟩, step168109⟩, step168110⟩, True.intro⟩, True.intro⟩, step168111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168112 : Forces 13 101 12 [1,2,0,0,10,0,7,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step168113 : Forces 13 101 12 [1,2,11,0,10,0,7,6,0,8,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step404397 : Forces 13 101 15 [1,2,0,11,10,0,7,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step404398 : Forces 13 101 15 [1,2,14,11,10,0,7,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404399 : Forces 13 101 15 [1,2,0,11,10,14,7,6,0,8,4,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step404400 : Forces 13 101 15 [1,2,0,11,10,0,7,6,14,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step350001 : Forces 13 101 14 [1,2,0,11,10,0,7,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404398⟩, True.intro⟩, True.intro⟩, step404399⟩, True.intro⟩, True.intro⟩, step404400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255381 : Forces 13 101 13 [1,2,0,11,10,0,7,6,0,8,4,5] [] Required := by
  refine advance 6 8 ?_ step350001
  decide +kernel

theorem step168114 : Forces 13 101 12 [1,2,0,11,10,0,7,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255381
  decide +kernel

theorem step168115 : Forces 13 101 12 [1,2,0,0,10,11,7,6,0,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step168116 : Forces 13 101 12 [1,2,0,0,10,0,7,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step102107 : Forces 13 101 11 [1,2,0,0,10,0,7,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step168112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168113⟩, step168114⟩, True.intro⟩, step168115⟩, True.intro⟩, True.intro⟩, step168116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102108 : Forces 13 101 11 [1,2,0,0,0,10,7,6,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step102109 : Forces 13 101 11 [1,2,0,0,0,0,7,6,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step51349 : Forces 13 101 10 [1,2,0,0,0,0,7,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step102104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102105⟩, step102106⟩, step102107⟩, step102108⟩, True.intro⟩, True.intro⟩, step102109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22955 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51349
  decide +kernel

theorem step10658 : Forces 13 101 8 [1,2,0,0,0,0,7,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step22949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22950⟩, step22951⟩, step22952⟩, step22953⟩, True.intro⟩, True.intro⟩, step22954⟩, step22955⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
