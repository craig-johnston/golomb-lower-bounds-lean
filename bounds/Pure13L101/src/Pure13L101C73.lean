import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22921 : Forces 13 101 9 [1,2,0,0,0,0,6,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22922 : Forces 13 101 9 [1,2,8,0,0,0,6,0,0,7,4,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step101966 : Forces 13 101 11 [1,2,0,8,0,0,6,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101967 : Forces 13 101 11 [1,2,10,8,0,0,6,0,0,7,4,5] [] Required := by
  refine priced 10 [(1,p 0x3299283913c52902946),(1,p 0x2a99283913c52902946)] ?_
  decide +kernel

theorem step255068 : Forces 13 101 13 [1,2,0,8,10,0,6,0,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255069 : Forces 13 101 13 [1,2,12,8,10,0,6,0,0,7,4,5] [] Required := by
  refine priced 9999 [(588,p 0xcb2520e4483143988),(588,p 0xbaa420e4473143188),(589,p 0x55121071e318a)] ?_
  decide +kernel

theorem step255070 : Forces 13 101 13 [1,2,0,8,10,12,6,0,0,7,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255071 : Forces 13 101 13 [1,2,0,8,10,0,6,12,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step349897 : Forces 13 101 14 [1,2,0,8,10,0,6,0,12,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step349898 : Forces 13 101 14 [1,2,13,8,10,0,6,0,12,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349899 : Forces 13 101 14 [1,2,0,8,10,13,6,0,12,7,4,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step349900 : Forces 13 101 14 [1,2,0,8,10,0,6,13,12,7,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step255072 : Forces 13 101 13 [1,2,0,8,10,0,6,0,12,7,4,5] [] Required := by
  refine splitGap ?_ step349897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349898⟩, True.intro⟩, True.intro⟩, step349899⟩, True.intro⟩, step349900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167822 : Forces 13 101 12 [1,2,0,8,10,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step255068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255069⟩, True.intro⟩, True.intro⟩, step255070⟩, True.intro⟩, step255071⟩, step255072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101968 : Forces 13 101 11 [1,2,0,8,10,0,6,0,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167822
  decide +kernel

theorem step101969 : Forces 13 101 11 [1,2,0,8,0,10,6,0,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101970 : Forces 13 101 11 [1,2,0,8,0,0,6,10,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101971 : Forces 13 101 11 [1,2,0,8,0,0,6,0,10,7,4,5] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step51326 : Forces 13 101 10 [1,2,0,8,0,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101967⟩, True.intro⟩, step101968⟩, step101969⟩, True.intro⟩, step101970⟩, step101971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22923 : Forces 13 101 9 [1,2,0,8,0,0,6,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51326
  decide +kernel

theorem step101972 : Forces 13 101 11 [1,2,0,0,8,0,6,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step101973 : Forces 13 101 11 [1,2,10,0,8,0,6,0,0,7,4,5] [] Required := by
  refine priced 8 [(1,p 0xaa2420e3c731458841842082102),(3,p 0x2a89083863182108)] ?_
  decide +kernel

theorem step255073 : Forces 13 101 13 [1,2,0,10,8,0,6,0,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255074 : Forces 13 101 13 [1,2,12,10,8,0,6,0,0,7,4,5] [] Required := by
  refine priced 9999 [(588,p 0xcb2520e4483143988),(588,p 0xbaa420e4473143188),(589,p 0x55121071e318a)] ?_
  decide +kernel

theorem step255075 : Forces 13 101 13 [1,2,0,10,8,12,6,0,0,7,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255076 : Forces 13 101 13 [1,2,0,10,8,0,6,12,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step349901 : Forces 13 101 14 [1,2,0,10,8,0,6,0,12,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step349902 : Forces 13 101 14 [1,2,13,10,8,0,6,0,12,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349903 : Forces 13 101 14 [1,2,0,10,8,13,6,0,12,7,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step349904 : Forces 13 101 14 [1,2,0,10,8,0,6,13,12,7,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step255077 : Forces 13 101 13 [1,2,0,10,8,0,6,0,12,7,4,5] [] Required := by
  refine splitGap ?_ step349901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349902⟩, True.intro⟩, True.intro⟩, step349903⟩, True.intro⟩, step349904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167823 : Forces 13 101 12 [1,2,0,10,8,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step255073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255074⟩, True.intro⟩, True.intro⟩, step255075⟩, True.intro⟩, step255076⟩, step255077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101974 : Forces 13 101 11 [1,2,0,10,8,0,6,0,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167823
  decide +kernel

theorem step101975 : Forces 13 101 11 [1,2,0,0,8,10,6,0,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101976 : Forces 13 101 11 [1,2,0,0,8,0,6,10,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101977 : Forces 13 101 11 [1,2,0,0,8,0,6,0,10,7,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51327 : Forces 13 101 10 [1,2,0,0,8,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101973⟩, step101974⟩, True.intro⟩, step101975⟩, True.intro⟩, step101976⟩, step101977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22924 : Forces 13 101 9 [1,2,0,0,8,0,6,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51327
  decide +kernel

theorem step101978 : Forces 13 101 11 [1,2,0,0,0,8,6,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step101979 : Forces 13 101 11 [1,2,10,0,0,8,6,0,0,7,4,5] [] Required := by
  refine priced 10000 [(10000,p 0x2529162108)] ?_
  decide +kernel

theorem step255078 : Forces 13 101 13 [1,2,0,10,0,8,6,0,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step255079 : Forces 13 101 13 [1,2,12,10,0,8,6,0,0,7,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step255080 : Forces 13 101 13 [1,2,0,10,12,8,6,0,0,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step349905 : Forces 13 101 14 [1,2,0,10,0,8,6,12,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349906 : Forces 13 101 14 [1,2,13,10,0,8,6,12,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432385 : Forces 13 101 16 [1,2,0,10,13,8,6,12,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432386 : Forces 13 101 16 [1,2,15,10,13,8,6,12,0,7,4,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step432387 : Forces 13 101 16 [1,2,0,10,13,8,6,12,15,7,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step404346 : Forces 13 101 15 [1,2,0,10,13,8,6,12,0,7,4,5] [] Required := by
  refine splitGap ?_ step432385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349907 : Forces 13 101 14 [1,2,0,10,13,8,6,12,0,7,4,5] [] Required := by
  refine advance 5 7 ?_ step404346
  decide +kernel

theorem step349908 : Forces 13 101 14 [1,2,0,10,0,8,6,12,13,7,4,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step255081 : Forces 13 101 13 [1,2,0,10,0,8,6,12,0,7,4,5] [] Required := by
  refine splitGap ?_ step349905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349906⟩, True.intro⟩, step349907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255082 : Forces 13 101 13 [1,2,0,10,0,8,6,0,12,7,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step167824 : Forces 13 101 12 [1,2,0,10,0,8,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step255078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255079⟩, True.intro⟩, step255080⟩, True.intro⟩, True.intro⟩, step255081⟩, step255082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101980 : Forces 13 101 11 [1,2,0,10,0,8,6,0,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167824
  decide +kernel

theorem step101981 : Forces 13 101 11 [1,2,0,0,10,8,6,0,0,7,4,5] [] Required := by
  refine priced 10001 [(1667,p 0x2e990838b1c318818c2),(1666,p 0x26890838b1c318818c2),(1667,p 0x4c84202108)] ?_
  decide +kernel

theorem step101982 : Forces 13 101 11 [1,2,0,0,0,8,6,10,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101983 : Forces 13 101 11 [1,2,0,0,0,8,6,0,10,7,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step51328 : Forces 13 101 10 [1,2,0,0,0,8,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101979⟩, step101980⟩, step101981⟩, True.intro⟩, True.intro⟩, step101982⟩, step101983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22925 : Forces 13 101 9 [1,2,0,0,0,8,6,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51328
  decide +kernel

theorem step101984 : Forces 13 101 11 [1,2,0,0,0,0,6,8,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step101985 : Forces 13 101 11 [1,2,10,0,0,0,6,8,0,7,4,5] [] Required := by
  refine priced 10000 [(10000,p 0x2529162108)] ?_
  decide +kernel

theorem step255083 : Forces 13 101 13 [1,2,0,10,0,0,6,8,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step255084 : Forces 13 101 13 [1,2,12,10,0,0,6,8,0,7,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349909 : Forces 13 101 14 [1,2,0,10,12,0,6,8,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349910 : Forces 13 101 14 [1,2,13,10,12,0,6,8,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432388 : Forces 13 101 16 [1,2,0,10,12,13,6,8,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432389 : Forces 13 101 16 [1,2,15,10,12,13,6,8,0,7,4,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step432390 : Forces 13 101 16 [1,2,0,10,12,13,6,8,15,7,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404347 : Forces 13 101 15 [1,2,0,10,12,13,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step432388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349911 : Forces 13 101 14 [1,2,0,10,12,13,6,8,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404347
  decide +kernel

theorem step349912 : Forces 13 101 14 [1,2,0,10,12,0,6,8,13,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step255085 : Forces 13 101 13 [1,2,0,10,12,0,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step349909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349910⟩, True.intro⟩, True.intro⟩, step349911⟩, True.intro⟩, True.intro⟩, step349912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349913 : Forces 13 101 14 [1,2,0,10,0,12,6,8,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349914 : Forces 13 101 14 [1,2,13,10,0,12,6,8,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432391 : Forces 13 101 16 [1,2,0,10,13,12,6,8,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432392 : Forces 13 101 16 [1,2,15,10,13,12,6,8,0,7,4,5] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step432393 : Forces 13 101 16 [1,2,0,10,13,12,6,8,15,7,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404348 : Forces 13 101 15 [1,2,0,10,13,12,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step432391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349915 : Forces 13 101 14 [1,2,0,10,13,12,6,8,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404348
  decide +kernel

theorem step349916 : Forces 13 101 14 [1,2,0,10,0,12,6,8,13,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step255086 : Forces 13 101 13 [1,2,0,10,0,12,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step349913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349914⟩, True.intro⟩, step349915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255087 : Forces 13 101 13 [1,2,0,10,0,0,6,8,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step167825 : Forces 13 101 12 [1,2,0,10,0,0,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step255083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255084⟩, True.intro⟩, step255085⟩, step255086⟩, True.intro⟩, True.intro⟩, step255087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101986 : Forces 13 101 11 [1,2,0,10,0,0,6,8,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167825
  decide +kernel

theorem step255088 : Forces 13 101 13 [1,2,0,0,10,0,6,8,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step255089 : Forces 13 101 13 [1,2,12,0,10,0,6,8,0,7,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349917 : Forces 13 101 14 [1,2,0,12,10,0,6,8,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349918 : Forces 13 101 14 [1,2,13,12,10,0,6,8,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432394 : Forces 13 101 16 [1,2,0,12,10,13,6,8,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432395 : Forces 13 101 16 [1,2,15,12,10,13,6,8,0,7,4,5] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step432396 : Forces 13 101 16 [1,2,0,12,10,13,6,8,15,7,4,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step404349 : Forces 13 101 15 [1,2,0,12,10,13,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step432394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349919 : Forces 13 101 14 [1,2,0,12,10,13,6,8,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404349
  decide +kernel

theorem step349920 : Forces 13 101 14 [1,2,0,12,10,0,6,8,13,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step255090 : Forces 13 101 13 [1,2,0,12,10,0,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step349917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349918⟩, True.intro⟩, True.intro⟩, step349919⟩, True.intro⟩, True.intro⟩, step349920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349921 : Forces 13 101 14 [1,2,0,0,10,12,6,8,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349922 : Forces 13 101 14 [1,2,13,0,10,12,6,8,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432397 : Forces 13 101 16 [1,2,0,13,10,12,6,8,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432398 : Forces 13 101 16 [1,2,15,13,10,12,6,8,0,7,4,5] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step432399 : Forces 13 101 16 [1,2,0,13,10,12,6,8,15,7,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step404350 : Forces 13 101 15 [1,2,0,13,10,12,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step432397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349923 : Forces 13 101 14 [1,2,0,13,10,12,6,8,0,7,4,5] [] Required := by
  refine advance 6 8 ?_ step404350
  decide +kernel

theorem step349924 : Forces 13 101 14 [1,2,0,0,10,12,6,8,13,7,4,5] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step255091 : Forces 13 101 13 [1,2,0,0,10,12,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step349921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349922⟩, step349923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255092 : Forces 13 101 13 [1,2,0,0,10,0,6,8,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step167826 : Forces 13 101 12 [1,2,0,0,10,0,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step255088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255089⟩, step255090⟩, True.intro⟩, step255091⟩, True.intro⟩, True.intro⟩, step255092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101987 : Forces 13 101 11 [1,2,0,0,10,0,6,8,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167826
  decide +kernel

theorem step101988 : Forces 13 101 11 [1,2,0,0,0,10,6,8,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101989 : Forces 13 101 11 [1,2,0,0,0,0,6,8,10,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step51329 : Forces 13 101 10 [1,2,0,0,0,0,6,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step101984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101985⟩, step101986⟩, step101987⟩, step101988⟩, True.intro⟩, True.intro⟩, step101989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22926 : Forces 13 101 9 [1,2,0,0,0,0,6,8,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51329
  decide +kernel

theorem step22927 : Forces 13 101 9 [1,2,0,0,0,0,6,0,8,7,4,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10652 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step22921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22922⟩, step22923⟩, step22924⟩, step22925⟩, True.intro⟩, step22926⟩, step22927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10653 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step10654 : Forces 13 101 8 [1,2,7,0,0,0,0,6,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
