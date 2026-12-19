import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22683 : Forces 13 101 9 [1,2,0,0,0,0,5,7,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22684 : Forces 13 101 9 [1,2,8,0,0,0,5,7,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51035 : Forces 13 101 10 [1,2,0,8,0,0,5,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51036 : Forces 13 101 10 [1,2,9,8,0,0,5,7,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step51037 : Forces 13 101 10 [1,2,0,8,9,0,5,7,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step166358 : Forces 13 101 12 [1,2,0,8,0,9,5,7,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166359 : Forces 13 101 12 [1,2,11,8,0,9,5,7,0,0,4,6] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step166360 : Forces 13 101 12 [1,2,0,8,11,9,5,7,0,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x32c96940a49c4a4c2c518828c2),(666,p 0x195c94a04a4e24418820c2)] ?_
  decide +kernel

theorem step166361 : Forces 13 101 12 [1,2,0,8,0,9,5,7,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166362 : Forces 13 101 12 [1,2,0,8,0,9,5,7,0,11,4,6] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step101362 : Forces 13 101 11 [1,2,0,8,0,9,5,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step166358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166359⟩, True.intro⟩, step166360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166361⟩, step166362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51038 : Forces 13 101 10 [1,2,0,8,0,9,5,7,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101362
  decide +kernel

theorem step51039 : Forces 13 101 10 [1,2,0,8,0,0,5,7,9,0,4,6] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step166363 : Forces 13 101 12 [1,2,0,8,0,0,5,7,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166364 : Forces 13 101 12 [1,2,11,8,0,0,5,7,0,9,4,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step166365 : Forces 13 101 12 [1,2,0,8,11,0,5,7,0,9,4,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step404128 : Forces 13 101 15 [1,2,0,8,0,11,5,7,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404129 : Forces 13 101 15 [1,2,14,8,0,11,5,7,0,9,4,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step432268 : Forces 13 101 16 [1,2,0,8,14,11,5,7,0,9,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432269 : Forces 13 101 16 [1,2,15,8,14,11,5,7,0,9,4,6] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step432270 : Forces 13 101 16 [1,2,0,8,14,11,5,7,15,9,4,6] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step404130 : Forces 13 101 15 [1,2,0,8,14,11,5,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step432268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404131 : Forces 13 101 15 [1,2,0,8,0,11,5,7,14,9,4,6] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step349388 : Forces 13 101 14 [1,2,0,8,0,11,5,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step404128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404129⟩, True.intro⟩, step404130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253488 : Forces 13 101 13 [1,2,0,8,0,11,5,7,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349388
  decide +kernel

theorem step166366 : Forces 13 101 12 [1,2,0,8,0,11,5,7,0,9,4,6] [] Required := by
  refine advance 6 8 ?_ step253488
  decide +kernel

theorem step166367 : Forces 13 101 12 [1,2,0,8,0,0,5,7,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101363 : Forces 13 101 11 [1,2,0,8,0,0,5,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step166363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166364⟩, True.intro⟩, step166365⟩, step166366⟩, True.intro⟩, True.intro⟩, step166367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51040 : Forces 13 101 10 [1,2,0,8,0,0,5,7,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101363
  decide +kernel

theorem step22685 : Forces 13 101 9 [1,2,0,8,0,0,5,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step51035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51036⟩, True.intro⟩, step51037⟩, step51038⟩, True.intro⟩, True.intro⟩, step51039⟩, step51040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51041 : Forces 13 101 10 [1,2,0,0,8,0,5,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51042 : Forces 13 101 10 [1,2,9,0,8,0,5,7,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step51043 : Forces 13 101 10 [1,2,0,9,8,0,5,7,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step51044 : Forces 13 101 10 [1,2,0,0,8,9,5,7,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51045 : Forces 13 101 10 [1,2,0,0,8,0,5,7,9,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step166368 : Forces 13 101 12 [1,2,0,0,8,0,5,7,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166369 : Forces 13 101 12 [1,2,11,0,8,0,5,7,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166370 : Forces 13 101 12 [1,2,0,11,8,0,5,7,0,9,4,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step166371 : Forces 13 101 12 [1,2,0,0,8,11,5,7,0,9,4,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step166372 : Forces 13 101 12 [1,2,0,0,8,0,5,7,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101364 : Forces 13 101 11 [1,2,0,0,8,0,5,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step166368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166369⟩, step166370⟩, True.intro⟩, step166371⟩, True.intro⟩, True.intro⟩, step166372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51046 : Forces 13 101 10 [1,2,0,0,8,0,5,7,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101364
  decide +kernel

theorem step22686 : Forces 13 101 9 [1,2,0,0,8,0,5,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step51041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51042⟩, step51043⟩, True.intro⟩, step51044⟩, True.intro⟩, True.intro⟩, step51045⟩, step51046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51047 : Forces 13 101 10 [1,2,0,0,0,8,5,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step51048 : Forces 13 101 10 [1,2,9,0,0,8,5,7,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step166373 : Forces 13 101 12 [1,2,0,9,0,8,5,7,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166374 : Forces 13 101 12 [1,2,11,9,0,8,5,7,0,0,4,6] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step166375 : Forces 13 101 12 [1,2,0,9,11,8,5,7,0,0,4,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step166376 : Forces 13 101 12 [1,2,0,9,0,8,5,7,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step404132 : Forces 13 101 15 [1,2,0,9,0,8,5,7,0,11,4,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404133 : Forces 13 101 15 [1,2,14,9,0,8,5,7,0,11,4,6] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step444550 : Forces 13 101 17 [1,2,0,9,14,8,5,7,0,11,4,6] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444551 : Forces 13 101 17 [1,2,16,9,14,8,5,7,0,11,4,6] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step444552 : Forces 13 101 17 [1,2,0,9,14,8,5,7,16,11,4,6] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step432271 : Forces 13 101 16 [1,2,0,9,14,8,5,7,0,11,4,6] [] Required := by
  refine splitGap ?_ step444550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404134 : Forces 13 101 15 [1,2,0,9,14,8,5,7,0,11,4,6] [] Required := by
  refine advance 9 11 ?_ step432271
  decide +kernel

theorem step404135 : Forces 13 101 15 [1,2,0,9,0,8,5,7,14,11,4,6] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step349389 : Forces 13 101 14 [1,2,0,9,0,8,5,7,0,11,4,6] [] Required := by
  refine splitGap ?_ step404132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404133⟩, True.intro⟩, step404134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253489 : Forces 13 101 13 [1,2,0,9,0,8,5,7,0,11,4,6] [] Required := by
  refine advance 5 7 ?_ step349389
  decide +kernel

theorem step166377 : Forces 13 101 12 [1,2,0,9,0,8,5,7,0,11,4,6] [] Required := by
  refine advance 6 8 ?_ step253489
  decide +kernel

theorem step101365 : Forces 13 101 11 [1,2,0,9,0,8,5,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step166373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166374⟩, True.intro⟩, step166375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166376⟩, step166377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51049 : Forces 13 101 10 [1,2,0,9,0,8,5,7,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101365
  decide +kernel

theorem step51050 : Forces 13 101 10 [1,2,0,0,9,8,5,7,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51051 : Forces 13 101 10 [1,2,0,0,0,8,5,7,9,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51052 : Forces 13 101 10 [1,2,0,0,0,8,5,7,0,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22687 : Forces 13 101 9 [1,2,0,0,0,8,5,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step51047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51048⟩, step51049⟩, step51050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51051⟩, step51052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22688 : Forces 13 101 9 [1,2,0,0,0,0,5,7,8,0,4,6] [] Required := by
  refine priced 9999 [(625,p 0x326292314816a3934d12c518828c2),(208,p 0x326292314816a3933cd2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step22689 : Forces 13 101 9 [1,2,0,0,0,0,5,7,0,8,4,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step10578 : Forces 13 101 8 [1,2,0,0,0,0,5,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step22683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22684⟩, step22685⟩, step22686⟩, step22687⟩, True.intro⟩, True.intro⟩, step22688⟩, step22689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22690 : Forces 13 101 9 [1,2,0,0,0,0,5,0,7,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22691 : Forces 13 101 9 [1,2,8,0,0,0,5,0,7,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22692 : Forces 13 101 9 [1,2,0,8,0,0,5,0,7,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x3262925ca41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step51053 : Forces 13 101 10 [1,2,0,0,8,0,5,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51054 : Forces 13 101 10 [1,2,9,0,8,0,5,0,7,0,4,6] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step51055 : Forces 13 101 10 [1,2,0,9,8,0,5,0,7,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step166378 : Forces 13 101 12 [1,2,0,0,8,9,5,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166379 : Forces 13 101 12 [1,2,11,0,8,9,5,0,7,0,4,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step253490 : Forces 13 101 13 [1,2,0,11,8,9,5,0,7,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253491 : Forces 13 101 13 [1,2,12,11,8,9,5,0,7,0,4,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step253492 : Forces 13 101 13 [1,2,0,11,8,9,5,12,7,0,4,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step253493 : Forces 13 101 13 [1,2,0,11,8,9,5,0,7,12,4,6] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step166380 : Forces 13 101 12 [1,2,0,11,8,9,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step253490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253492⟩, True.intro⟩, step253493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166381 : Forces 13 101 12 [1,2,0,0,8,9,5,11,7,0,4,6] [] Required := by
  refine priced 10000 [(926,p 0x3262922d4814a38f2c518828c2),(185,p 0xc96a48b1c318818c2),(370,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166382 : Forces 13 101 12 [1,2,0,0,8,9,5,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step101366 : Forces 13 101 11 [1,2,0,0,8,9,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step166378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166379⟩, step166380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166381⟩, True.intro⟩, step166382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51056 : Forces 13 101 10 [1,2,0,0,8,9,5,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101366
  decide +kernel

theorem step51057 : Forces 13 101 10 [1,2,0,0,8,0,5,9,7,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step51058 : Forces 13 101 10 [1,2,0,0,8,0,5,0,7,9,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22693 : Forces 13 101 9 [1,2,0,0,8,0,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step51053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51054⟩, step51055⟩, True.intro⟩, step51056⟩, True.intro⟩, step51057⟩, True.intro⟩, step51058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51059 : Forces 13 101 10 [1,2,0,0,0,8,5,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step51060 : Forces 13 101 10 [1,2,9,0,0,8,5,0,7,0,4,6] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(714,p 0x16a51321071a2108),(714,p 0x21081a2108)] ?_
  decide +kernel

theorem step51061 : Forces 13 101 10 [1,2,0,9,0,8,5,0,7,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step166383 : Forces 13 101 12 [1,2,0,0,9,8,5,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166384 : Forces 13 101 12 [1,2,11,0,9,8,5,0,7,0,4,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step166385 : Forces 13 101 12 [1,2,0,11,9,8,5,0,7,0,4,6] [] Required := by
  refine priced 10002 [(196,p 0xc98a49931071683094144a083c718838c2),(196,p 0x64c524a928389418420a24418820c2),(981,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step166386 : Forces 13 101 12 [1,2,0,0,9,8,5,11,7,0,4,6] [] Required := by
  refine priced 10000 [(926,p 0x3262922d4814a38f2c518828c2),(185,p 0xc96a48b1c318818c2),(370,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166387 : Forces 13 101 12 [1,2,0,0,9,8,5,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step101367 : Forces 13 101 11 [1,2,0,0,9,8,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step166383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166384⟩, step166385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166386⟩, True.intro⟩, step166387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51062 : Forces 13 101 10 [1,2,0,0,9,8,5,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101367
  decide +kernel

theorem step51063 : Forces 13 101 10 [1,2,0,0,0,8,5,9,7,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51064 : Forces 13 101 10 [1,2,0,0,0,8,5,0,7,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22694 : Forces 13 101 9 [1,2,0,0,0,8,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step51059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51060⟩, step51061⟩, step51062⟩, True.intro⟩, True.intro⟩, step51063⟩, True.intro⟩, step51064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22695 : Forces 13 101 9 [1,2,0,0,0,0,5,8,7,0,4,6] [] Required := by
  refine priced 9999 [(625,p 0x326292314816a3934d12c518828c2),(208,p 0x326292314816a3933cd2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step22696 : Forces 13 101 9 [1,2,0,0,0,0,5,0,7,8,4,6] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10579 : Forces 13 101 8 [1,2,0,0,0,0,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step22690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22691⟩, step22692⟩, step22693⟩, step22694⟩, True.intro⟩, step22695⟩, True.intro⟩, step22696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22697 : Forces 13 101 9 [1,2,0,0,0,0,5,0,0,7,4,6] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22698 : Forces 13 101 9 [1,2,8,0,0,0,5,0,0,7,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51065 : Forces 13 101 10 [1,2,0,8,0,0,5,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51066 : Forces 13 101 10 [1,2,9,8,0,0,5,0,0,7,4,6] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step51067 : Forces 13 101 10 [1,2,0,8,9,0,5,0,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step253494 : Forces 13 101 13 [1,2,0,8,0,9,5,0,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step253495 : Forces 13 101 13 [1,2,12,8,0,9,5,0,0,7,4,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step349390 : Forces 13 101 14 [1,2,0,8,12,9,5,0,0,7,4,6] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349391 : Forces 13 101 14 [1,2,13,8,12,9,5,0,0,7,4,6] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step432272 : Forces 13 101 16 [1,2,0,8,12,9,5,13,0,7,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432273 : Forces 13 101 16 [1,2,15,8,12,9,5,13,0,7,4,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432274 : Forces 13 101 16 [1,2,0,8,12,9,5,13,15,7,4,6] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step404136 : Forces 13 101 15 [1,2,0,8,12,9,5,13,0,7,4,6] [] Required := by
  refine splitGap ?_ step432272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349392 : Forces 13 101 14 [1,2,0,8,12,9,5,13,0,7,4,6] [] Required := by
  refine advance 5 7 ?_ step404136
  decide +kernel

theorem step349393 : Forces 13 101 14 [1,2,0,8,12,9,5,0,13,7,4,6] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step253496 : Forces 13 101 13 [1,2,0,8,12,9,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step349390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349392⟩, step349393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253497 : Forces 13 101 13 [1,2,0,8,0,9,5,12,0,7,4,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step253498 : Forces 13 101 13 [1,2,0,8,0,9,5,0,12,7,4,6] [] Required := by
  refine priced 6 [(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step166388 : Forces 13 101 12 [1,2,0,8,0,9,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step253494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253495⟩, True.intro⟩, step253496⟩, True.intro⟩, True.intro⟩, step253497⟩, step253498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101368 : Forces 13 101 11 [1,2,0,8,0,9,5,0,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166388
  decide +kernel

theorem step51068 : Forces 13 101 10 [1,2,0,8,0,9,5,0,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101368
  decide +kernel

theorem step253499 : Forces 13 101 13 [1,2,0,8,0,0,5,9,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253500 : Forces 13 101 13 [1,2,12,8,0,0,5,9,0,7,4,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349394 : Forces 13 101 14 [1,2,0,8,12,0,5,9,0,7,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349395 : Forces 13 101 14 [1,2,13,8,12,0,5,9,0,7,4,6] [] Required := by
  refine priced 9997 [(937,p 0x64c4a0524e4483143988),(313,p 0xa4a4398c),(1875,p 0x318c)] ?_
  decide +kernel

theorem step432275 : Forces 13 101 16 [1,2,0,8,12,13,5,9,0,7,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432276 : Forces 13 101 16 [1,2,15,8,12,13,5,9,0,7,4,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432277 : Forces 13 101 16 [1,2,0,8,12,13,5,9,15,7,4,6] [] Required := by
  refine priced 9 [(1,p 0x2c518828c2)] ?_
  decide +kernel

theorem step404137 : Forces 13 101 15 [1,2,0,8,12,13,5,9,0,7,4,6] [] Required := by
  refine splitGap ?_ step432275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349396 : Forces 13 101 14 [1,2,0,8,12,13,5,9,0,7,4,6] [] Required := by
  refine advance 6 8 ?_ step404137
  decide +kernel

theorem step349397 : Forces 13 101 14 [1,2,0,8,12,0,5,9,13,7,4,6] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step253501 : Forces 13 101 13 [1,2,0,8,12,0,5,9,0,7,4,6] [] Required := by
  refine splitGap ?_ step349394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349395⟩, True.intro⟩, True.intro⟩, step349396⟩, True.intro⟩, True.intro⟩, step349397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253502 : Forces 13 101 13 [1,2,0,8,0,12,5,9,0,7,4,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step253503 : Forces 13 101 13 [1,2,0,8,0,0,5,9,12,7,4,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step166389 : Forces 13 101 12 [1,2,0,8,0,0,5,9,0,7,4,6] [] Required := by
  refine splitGap ?_ step253499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253500⟩, True.intro⟩, step253501⟩, step253502⟩, True.intro⟩, True.intro⟩, step253503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101369 : Forces 13 101 11 [1,2,0,8,0,0,5,9,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166389
  decide +kernel

theorem step51069 : Forces 13 101 10 [1,2,0,8,0,0,5,9,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101369
  decide +kernel

theorem step51070 : Forces 13 101 10 [1,2,0,8,0,0,5,0,9,7,4,6] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step22699 : Forces 13 101 9 [1,2,0,8,0,0,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step51065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51066⟩, True.intro⟩, step51067⟩, step51068⟩, True.intro⟩, step51069⟩, step51070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51071 : Forces 13 101 10 [1,2,0,0,8,0,5,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51072 : Forces 13 101 10 [1,2,9,0,8,0,5,0,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step51073 : Forces 13 101 10 [1,2,0,9,8,0,5,0,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step51074 : Forces 13 101 10 [1,2,0,0,8,9,5,0,0,7,4,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step51075 : Forces 13 101 10 [1,2,0,0,8,0,5,9,0,7,4,6] [] Required := by
  refine priced 10004 [(556,p 0xc98940b49c990628f2c518828c2),(1666,p 0xa4a478c628b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step51076 : Forces 13 101 10 [1,2,0,0,8,0,5,0,9,7,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22700 : Forces 13 101 9 [1,2,0,0,8,0,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step51071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51072⟩, step51073⟩, True.intro⟩, step51074⟩, True.intro⟩, step51075⟩, step51076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51077 : Forces 13 101 10 [1,2,0,0,0,8,5,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step51078 : Forces 13 101 10 [1,2,9,0,0,8,5,0,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step51079 : Forces 13 101 10 [1,2,0,9,0,8,5,0,0,7,4,6] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step51080 : Forces 13 101 10 [1,2,0,0,9,8,5,0,0,7,4,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step51081 : Forces 13 101 10 [1,2,0,0,0,8,5,9,0,7,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a5034b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step51082 : Forces 13 101 10 [1,2,0,0,0,8,5,0,9,7,4,6] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step22701 : Forces 13 101 9 [1,2,0,0,0,8,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step51077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51078⟩, step51079⟩, step51080⟩, True.intro⟩, True.intro⟩, step51081⟩, step51082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22702 : Forces 13 101 9 [1,2,0,0,0,0,5,8,0,7,4,6] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(370,p 0x12948f2cb1c318818c2),(741,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step22703 : Forces 13 101 9 [1,2,0,0,0,0,5,0,8,7,4,6] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10580 : Forces 13 101 8 [1,2,0,0,0,0,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step22697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22698⟩, step22699⟩, step22700⟩, step22701⟩, True.intro⟩, step22702⟩, step22703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4257 : Forces 13 101 7 [1,2,0,0,0,0,0,5,0,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504d344f2c518828c2),(1,p 0x64c62ccb24a504d13cd24418820c2),(1,p 0x64c62cca64a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4258 : Forces 13 101 7 [1,2,6,0,0,0,0,5,0,0,4,0] [] Required := by
  refine priced 10002 [(411,p 0x32631665931282a9a268c41852082902),(222,p 0x3263166593128269a268c41852082902),(126,p 0x3263166592d28268a268a41852082902),(159,p 0x3263166572928268a258a41852082902),(601,p 0xc98c5994c94a08a26922106),(32,p 0xc98c5994c94a089a5922106),(31,p 0x3263165494a489a294a),(665,p 0x6318)] ?_
  decide +kernel

theorem step4259 : Forces 13 101 7 [1,2,0,6,0,0,0,5,0,0,4,0] [] Required := by
  refine priced 10001 [(106,p 0x32631665931282eaa2414834618830c2),(476,p 0x32631665931282e9a2414834518828c2),(53,p 0x32631665931282a8a239482c518828c2),(106,p 0x32631665729282289e314824418820c2),(211,p 0x32631665729282289a314824418820c2),(106,p 0x32631665525282289a314824418820c2),(159,p 0x32631665525282289a294824418820c2)] ?_
  decide +kernel

theorem step4260 : Forces 13 101 7 [1,2,0,0,6,0,0,5,0,0,4,0] [] Required := by
  refine priced 9997 [(256,p 0x32631665931282e992629134618830c2),(257,p 0x32631665931282a990628f2c518828c2),(256,p 0x326316659312826890628d2c518828c2),(769,p 0x32631665325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step10581 : Forces 13 101 8 [1,2,0,0,0,6,0,5,0,0,4,0] [7] Required := by
  refine priced 18 [(1,p 0x32631665931282649cc44f2c518828c2),(1,p 0x32631665925282641cc3cd24418820c2),(1,p 0x32631665325282239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step10582 : Forces 13 101 8 [1,2,7,0,0,6,0,5,0,0,4,0] [] Required := by
  refine priced 10002 [(411,p 0x19318b32c98941524e62268c41852082902),(222,p 0x19318b32c98941324e62268c41852082902),(126,p 0x19318b32c96941320e62268a41852082902),(159,p 0x19318b32b94941320e62258a41852082902),(601,p 0x64c62cca64a504483986922106),(32,p 0x19318b32992940839c5922106),(31,p 0x64c62ca92948839c294a),(665,p 0x6318)] ?_
  decide +kernel

theorem step10583 : Forces 13 101 8 [1,2,0,7,0,6,0,5,0,0,4,0] [] Required := by
  refine priced 10000 [(268,p 0x19318b32c98941928e622414834518828c2),(17,p 0x19318b32c98941324e622394834518828c2),(453,p 0x19318b32c98941324e62239482c518828c2),(17,p 0x19318b32c98941120e61e31482c518828c2),(470,p 0x19318b32a92941120e61a314824418820c2),(25,p 0x326316314a10738b14a41220c4),(59,p 0x64c62c6294),(4178,p 0x6318)] ?_
  decide +kernel

theorem step10584 : Forces 13 101 8 [1,2,0,0,7,6,0,5,0,0,4,0] [] Required := by
  refine priced 10000 [(833,p 0x19318b32c98941324e610728f2c518828c2),(834,p 0xc98c5994c94a088e730b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step10585 : Forces 13 101 8 [1,2,0,0,0,6,7,5,0,0,4,0] [] Required := by
  refine priced 10002 [(667,p 0x19318b32c96940a49c4a4c44f24418820c2),(666,p 0xc98c5994c94a04a4e3cd24418820c2),(667,p 0x64c62cca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step10586 : Forces 13 101 8 [1,2,0,0,0,6,0,5,7,0,4,0] [] Required := by
  refine priced 73 [(1,p 0x19318b32629231482e51cc4cf2c518828c2),(5,p 0x19318b32629231482649cc44f2c518828c2),(1,p 0x19318b32629231482649cc44d2c518828c2),(1,p 0x19318b325a9229482649cc3c924418820c2)] ?_
  decide +kernel

theorem step10587 : Forces 13 101 8 [1,2,0,0,0,6,0,5,0,7,4,0] [] Required := by
  refine priced 9999 [(476,p 0x19318b18c51931282e51cc45134618830c2),(357,p 0x19318b18c5172d282241cc34d24418820c2),(238,p 0x19318b18c51525282241cc34b1c318818c2),(239,p 0x19318b18c51325282239cc34b1c318818c2),(238,p 0x19318b18c51325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22704 : Forces 13 101 9 [1,2,0,0,0,6,0,5,0,0,4,7] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22705 : Forces 13 101 9 [1,2,8,0,0,6,0,5,0,0,4,7] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22706 : Forces 13 101 9 [1,2,0,8,0,6,0,5,0,0,4,7] [] Required := by
  refine priced 10003 [(417,p 0x32c98941728e622414834618830c2),(416,p 0x32b94941320e61e314824418820c2),(417,p 0x32b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step51083 : Forces 13 101 10 [1,2,0,0,8,6,0,5,0,0,4,7] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step51084 : Forces 13 101 10 [1,2,9,0,8,6,0,5,0,0,4,7] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51085 : Forces 13 101 10 [1,2,0,9,8,6,0,5,0,0,4,7] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step51086 : Forces 13 101 10 [1,2,0,0,8,6,9,5,0,0,4,7] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step51087 : Forces 13 101 10 [1,2,0,0,8,6,0,5,9,0,4,7] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step101370 : Forces 13 101 11 [1,2,0,0,8,6,0,5,0,9,4,7] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101371 : Forces 13 101 11 [1,2,10,0,8,6,0,5,0,9,4,7] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step101372 : Forces 13 101 11 [1,2,0,10,8,6,0,5,0,9,4,7] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step101373 : Forces 13 101 11 [1,2,0,0,8,6,10,5,0,9,4,7] [] Required := by
  refine priced 10006 [(556,p 0x3262502d2714931134618830c2),(833,p 0xa92940b1c318818c2),(278,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step101374 : Forces 13 101 11 [1,2,0,0,8,6,0,5,10,9,4,7] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step51088 : Forces 13 101 10 [1,2,0,0,8,6,0,5,0,9,4,7] [] Required := by
  refine splitGap ?_ step101370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101371⟩, step101372⟩, True.intro⟩, True.intro⟩, step101373⟩, True.intro⟩, step101374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22707 : Forces 13 101 9 [1,2,0,0,8,6,0,5,0,0,4,7] [] Required := by
  refine splitGap ?_ step51083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51084⟩, step51085⟩, True.intro⟩, True.intro⟩, step51086⟩, True.intro⟩, step51087⟩, step51088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22708 : Forces 13 101 9 [1,2,0,0,0,6,8,5,0,0,4,7] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22709 : Forces 13 101 9 [1,2,0,0,0,6,0,5,8,0,4,7] [] Required := by
  refine priced 33 [(1,p 0x32629231482a49cc4cd2c518828c2),(2,p 0x3262922d482649cc44d2c518828c2),(1,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step51089 : Forces 13 101 10 [1,2,0,0,0,6,0,5,0,8,4,7] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51090 : Forces 13 101 10 [1,2,9,0,0,6,0,5,0,8,4,7] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51091 : Forces 13 101 10 [1,2,0,9,0,6,0,5,0,8,4,7] [] Required := by
  refine priced 10003 [(417,p 0xc98941728e622414834618830c2),(416,p 0xb94941320e61e314824418820c2),(417,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step101375 : Forces 13 101 11 [1,2,0,0,9,6,0,5,0,8,4,7] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101376 : Forces 13 101 11 [1,2,10,0,9,6,0,5,0,8,4,7] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step101377 : Forces 13 101 11 [1,2,0,10,9,6,0,5,0,8,4,7] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step101378 : Forces 13 101 11 [1,2,0,0,9,6,10,5,0,8,4,7] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step101379 : Forces 13 101 11 [1,2,0,0,9,6,0,5,10,8,4,7] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step51092 : Forces 13 101 10 [1,2,0,0,9,6,0,5,0,8,4,7] [] Required := by
  refine splitGap ?_ step101375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101376⟩, step101377⟩, True.intro⟩, True.intro⟩, step101378⟩, True.intro⟩, step101379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51093 : Forces 13 101 10 [1,2,0,0,0,6,9,5,0,8,4,7] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a5034b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step51094 : Forces 13 101 10 [1,2,0,0,0,6,0,5,9,8,4,7] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22710 : Forces 13 101 9 [1,2,0,0,0,6,0,5,0,8,4,7] [] Required := by
  refine splitGap ?_ step51089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51090⟩, step51091⟩, step51092⟩, True.intro⟩, step51093⟩, True.intro⟩, step51094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10588 : Forces 13 101 8 [1,2,0,0,0,6,0,5,0,0,4,7] [] Required := by
  refine splitGap ?_ step22704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22705⟩, step22706⟩, step22707⟩, True.intro⟩, step22708⟩, True.intro⟩, step22709⟩, step22710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4261 : Forces 13 101 7 [1,2,0,0,0,6,0,5,0,0,4,0] [] Required := by
  refine splitGap ?_ step10581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10582⟩, step10583⟩, step10584⟩, True.intro⟩, step10585⟩, True.intro⟩, step10586⟩, step10587⟩, True.intro⟩, step10588⟩
  decide +kernel

theorem step4262 : Forces 13 101 7 [1,2,0,0,0,0,6,5,0,0,4,0] [] Required := by
  refine priced 10004 [(556,p 0x32631665931281693934512c518828c2),(277,p 0x32631665725281293913cb24418820c2),(278,p 0x32631665325281293913cb24418820c2),(556,p 0x19318b32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step4263 : Forces 13 101 7 [1,2,0,0,0,0,0,5,6,0,4,0] [] Required := by
  refine priced 10000 [(185,p 0x32631664c524629055344f2c518828c2),(741,p 0x32631664c52462904d344f2c518828c2),(185,p 0x32631664c5245a904d344924418820c2)] ?_
  decide +kernel

end Pure13L101
