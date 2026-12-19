import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96857 : Forces 13 101 10 [3,1,0,6,8,0,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step96858 : Forces 13 101 10 [3,1,9,6,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step161898 : Forces 13 101 11 [3,1,0,6,8,9,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step161899 : Forces 13 101 11 [3,1,10,6,8,9,0,0,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step246886 : Forces 13 101 12 [3,1,0,6,8,9,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step246887 : Forces 13 101 12 [3,1,11,6,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step343001 : Forces 13 101 13 [3,1,0,6,8,9,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343002 : Forces 13 101 13 [3,1,12,6,8,9,10,11,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step343003 : Forces 13 101 13 [3,1,0,6,8,9,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343004 : Forces 13 101 13 [3,1,0,6,8,9,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246888 : Forces 13 101 12 [3,1,0,6,8,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343003⟩, step343004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343005 : Forces 13 101 13 [3,1,0,6,8,9,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343006 : Forces 13 101 13 [3,1,12,6,8,9,10,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step343007 : Forces 13 101 13 [3,1,0,6,8,9,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343008 : Forces 13 101 13 [3,1,0,6,8,9,10,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246889 : Forces 13 101 12 [3,1,0,6,8,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343007⟩, True.intro⟩, step343008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343009 : Forces 13 101 13 [3,1,0,6,8,9,10,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343010 : Forces 13 101 13 [3,1,12,6,8,9,10,0,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401005 : Forces 13 101 14 [3,1,0,6,8,9,10,12,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401006 : Forces 13 101 14 [3,1,13,6,8,9,10,12,0,11,5,2] [] Required := by
  refine collision 0 5 5 8 31 ?_
  decide +kernel

theorem step401007 : Forces 13 101 14 [3,1,0,6,8,9,10,12,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step343011 : Forces 13 101 13 [3,1,0,6,8,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step401005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343012 : Forces 13 101 13 [3,1,0,6,8,9,10,0,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step246890 : Forces 13 101 12 [3,1,0,6,8,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step343009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343011⟩, step343012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161900 : Forces 13 101 11 [3,1,0,6,8,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step246886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246888⟩, step246889⟩, step246890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246891 : Forces 13 101 12 [3,1,0,6,8,9,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step246892 : Forces 13 101 12 [3,1,11,6,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step343013 : Forces 13 101 13 [3,1,0,6,8,9,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343014 : Forces 13 101 13 [3,1,12,6,8,9,11,10,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step401008 : Forces 13 101 14 [3,1,0,6,8,9,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401009 : Forces 13 101 14 [3,1,13,6,8,9,11,10,12,0,5,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step401010 : Forces 13 101 14 [3,1,0,6,8,9,11,10,12,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343015 : Forces 13 101 13 [3,1,0,6,8,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343016 : Forces 13 101 13 [3,1,0,6,8,9,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246893 : Forces 13 101 12 [3,1,0,6,8,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step343013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343015⟩, step343016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343017 : Forces 13 101 13 [3,1,0,6,8,9,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343018 : Forces 13 101 13 [3,1,12,6,8,9,0,10,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step343019 : Forces 13 101 13 [3,1,0,6,8,9,12,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343020 : Forces 13 101 13 [3,1,0,6,8,9,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246894 : Forces 13 101 12 [3,1,0,6,8,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343019⟩, True.intro⟩, True.intro⟩, step343020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343021 : Forces 13 101 13 [3,1,0,6,8,9,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343022 : Forces 13 101 13 [3,1,12,6,8,9,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401011 : Forces 13 101 14 [3,1,0,6,8,9,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401012 : Forces 13 101 14 [3,1,13,6,8,9,12,10,0,11,5,2] [] Required := by
  refine collision 0 5 5 8 31 ?_
  decide +kernel

theorem step401013 : Forces 13 101 14 [3,1,0,6,8,9,12,10,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step343023 : Forces 13 101 13 [3,1,0,6,8,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step401011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343024 : Forces 13 101 13 [3,1,0,6,8,9,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step246895 : Forces 13 101 12 [3,1,0,6,8,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343023⟩, True.intro⟩, step343024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161901 : Forces 13 101 11 [3,1,0,6,8,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step246891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246893⟩, True.intro⟩, step246894⟩, step246895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246896 : Forces 13 101 12 [3,1,0,6,8,9,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246897 : Forces 13 101 12 [3,1,11,6,8,9,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step343025 : Forces 13 101 13 [3,1,0,6,8,9,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343026 : Forces 13 101 13 [3,1,12,6,8,9,11,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step343027 : Forces 13 101 13 [3,1,0,6,8,9,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step343028 : Forces 13 101 13 [3,1,0,6,8,9,11,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246898 : Forces 13 101 12 [3,1,0,6,8,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343027⟩, True.intro⟩, step343028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343029 : Forces 13 101 13 [3,1,0,6,8,9,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343030 : Forces 13 101 13 [3,1,12,6,8,9,0,11,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step343031 : Forces 13 101 13 [3,1,0,6,8,9,12,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343032 : Forces 13 101 13 [3,1,0,6,8,9,0,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246899 : Forces 13 101 12 [3,1,0,6,8,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343031⟩, True.intro⟩, True.intro⟩, step343032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343033 : Forces 13 101 13 [3,1,0,6,8,9,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step343034 : Forces 13 101 13 [3,1,12,6,8,9,0,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343035 : Forces 13 101 13 [3,1,0,6,8,9,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step401014 : Forces 13 101 14 [3,1,0,6,8,9,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401015 : Forces 13 101 14 [3,1,13,6,8,9,0,12,10,11,5,2] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step401016 : Forces 13 101 14 [3,1,0,6,8,9,13,12,10,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step343036 : Forces 13 101 13 [3,1,0,6,8,9,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246900 : Forces 13 101 12 [3,1,0,6,8,9,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343035⟩, step343036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161902 : Forces 13 101 11 [3,1,0,6,8,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step246896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246898⟩, step246899⟩, True.intro⟩, step246900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161903 : Forces 13 101 11 [3,1,0,6,8,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96859 : Forces 13 101 10 [3,1,0,6,8,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step161898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161900⟩, step161901⟩, step161902⟩, step161903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161904 : Forces 13 101 11 [3,1,0,6,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step161905 : Forces 13 101 11 [3,1,10,6,8,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step246901 : Forces 13 101 12 [3,1,0,6,8,10,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step246902 : Forces 13 101 12 [3,1,11,6,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step343037 : Forces 13 101 13 [3,1,0,6,8,10,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343038 : Forces 13 101 13 [3,1,12,6,8,10,9,11,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step401017 : Forces 13 101 14 [3,1,0,6,8,10,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401018 : Forces 13 101 14 [3,1,13,6,8,10,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step401019 : Forces 13 101 14 [3,1,0,6,8,10,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343039 : Forces 13 101 13 [3,1,0,6,8,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step401017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343040 : Forces 13 101 13 [3,1,0,6,8,10,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246903 : Forces 13 101 12 [3,1,0,6,8,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343039⟩, step343040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343041 : Forces 13 101 13 [3,1,0,6,8,10,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343042 : Forces 13 101 13 [3,1,12,6,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step401020 : Forces 13 101 14 [3,1,0,6,8,10,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401021 : Forces 13 101 14 [3,1,13,6,8,10,9,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step401022 : Forces 13 101 14 [3,1,0,6,8,10,9,12,11,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step343043 : Forces 13 101 13 [3,1,0,6,8,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343044 : Forces 13 101 13 [3,1,0,6,8,10,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246904 : Forces 13 101 12 [3,1,0,6,8,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343043⟩, True.intro⟩, step343044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246905 : Forces 13 101 12 [3,1,0,6,8,10,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step161906 : Forces 13 101 11 [3,1,0,6,8,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step246901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246903⟩, step246904⟩, step246905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246906 : Forces 13 101 12 [3,1,0,6,8,0,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step246907 : Forces 13 101 12 [3,1,11,6,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step246908 : Forces 13 101 12 [3,1,0,6,8,11,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step343045 : Forces 13 101 13 [3,1,0,6,8,0,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343046 : Forces 13 101 13 [3,1,12,6,8,0,9,10,11,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step343047 : Forces 13 101 13 [3,1,0,6,8,12,9,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343048 : Forces 13 101 13 [3,1,0,6,8,0,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step246909 : Forces 13 101 12 [3,1,0,6,8,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343046⟩, True.intro⟩, True.intro⟩, step343047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343049 : Forces 13 101 13 [3,1,0,6,8,0,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343050 : Forces 13 101 13 [3,1,12,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401023 : Forces 13 101 14 [3,1,0,6,8,12,9,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401024 : Forces 13 101 14 [3,1,13,6,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step401025 : Forces 13 101 14 [3,1,0,6,8,12,9,10,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step343051 : Forces 13 101 13 [3,1,0,6,8,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step401023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401026 : Forces 13 101 14 [3,1,0,6,8,0,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401027 : Forces 13 101 14 [3,1,13,6,8,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step401028 : Forces 13 101 14 [3,1,0,6,8,13,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step343052 : Forces 13 101 13 [3,1,0,6,8,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step401026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401027⟩, True.intro⟩, True.intro⟩, step401028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246910 : Forces 13 101 12 [3,1,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343050⟩, True.intro⟩, True.intro⟩, step343051⟩, True.intro⟩, True.intro⟩, step343052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161907 : Forces 13 101 11 [3,1,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step246906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246907⟩, True.intro⟩, True.intro⟩, step246908⟩, True.intro⟩, True.intro⟩, step246909⟩, step246910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246911 : Forces 13 101 12 [3,1,0,6,8,0,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246912 : Forces 13 101 12 [3,1,11,6,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step343053 : Forces 13 101 13 [3,1,0,6,8,11,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343054 : Forces 13 101 13 [3,1,12,6,8,11,9,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step401029 : Forces 13 101 14 [3,1,0,6,8,11,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401030 : Forces 13 101 14 [3,1,13,6,8,11,9,12,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step401031 : Forces 13 101 14 [3,1,0,6,8,11,9,12,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343055 : Forces 13 101 13 [3,1,0,6,8,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step401029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343056 : Forces 13 101 13 [3,1,0,6,8,11,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step246913 : Forces 13 101 12 [3,1,0,6,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343055⟩, True.intro⟩, step343056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343057 : Forces 13 101 13 [3,1,0,6,8,0,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343058 : Forces 13 101 13 [3,1,12,6,8,0,9,11,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step343059 : Forces 13 101 13 [3,1,0,6,8,12,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401032 : Forces 13 101 14 [3,1,0,6,8,0,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401033 : Forces 13 101 14 [3,1,13,6,8,0,9,11,10,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401034 : Forces 13 101 14 [3,1,0,6,8,13,9,11,10,12,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343060 : Forces 13 101 13 [3,1,0,6,8,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step401032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401033⟩, True.intro⟩, True.intro⟩, step401034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246914 : Forces 13 101 12 [3,1,0,6,8,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343058⟩, True.intro⟩, True.intro⟩, step343059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343061 : Forces 13 101 13 [3,1,0,6,8,0,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343062 : Forces 13 101 13 [3,1,12,6,8,0,9,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343063 : Forces 13 101 13 [3,1,0,6,8,12,9,0,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343064 : Forces 13 101 13 [3,1,0,6,8,0,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step246915 : Forces 13 101 12 [3,1,0,6,8,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343062⟩, True.intro⟩, True.intro⟩, step343063⟩, True.intro⟩, step343064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161908 : Forces 13 101 11 [3,1,0,6,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step246911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246912⟩, True.intro⟩, True.intro⟩, step246913⟩, True.intro⟩, step246914⟩, True.intro⟩, step246915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246916 : Forces 13 101 12 [3,1,0,6,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246917 : Forces 13 101 12 [3,1,11,6,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step343065 : Forces 13 101 13 [3,1,0,6,8,11,9,0,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343066 : Forces 13 101 13 [3,1,12,6,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step401035 : Forces 13 101 14 [3,1,0,6,8,11,9,12,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401036 : Forces 13 101 14 [3,1,13,6,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401037 : Forces 13 101 14 [3,1,0,6,8,11,9,12,13,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step343067 : Forces 13 101 13 [3,1,0,6,8,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step401035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401038 : Forces 13 101 14 [3,1,0,6,8,11,9,0,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401039 : Forces 13 101 14 [3,1,13,6,8,11,9,0,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401040 : Forces 13 101 14 [3,1,0,6,8,11,9,13,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step343068 : Forces 13 101 13 [3,1,0,6,8,11,9,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step401038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246918 : Forces 13 101 12 [3,1,0,6,8,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step343065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343067⟩, step343068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343069 : Forces 13 101 13 [3,1,0,6,8,0,9,11,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343070 : Forces 13 101 13 [3,1,12,6,8,0,9,11,0,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step343071 : Forces 13 101 13 [3,1,0,6,8,12,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step401041 : Forces 13 101 14 [3,1,0,6,8,0,9,11,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401042 : Forces 13 101 14 [3,1,13,6,8,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401043 : Forces 13 101 14 [3,1,0,6,8,13,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343072 : Forces 13 101 13 [3,1,0,6,8,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step401041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401042⟩, True.intro⟩, True.intro⟩, step401043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246919 : Forces 13 101 12 [3,1,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step343069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343070⟩, True.intro⟩, True.intro⟩, step343071⟩, True.intro⟩, True.intro⟩, step343072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343073 : Forces 13 101 13 [3,1,0,6,8,0,9,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343074 : Forces 13 101 13 [3,1,12,6,8,0,9,0,11,10,5,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step343075 : Forces 13 101 13 [3,1,0,6,8,12,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343076 : Forces 13 101 13 [3,1,0,6,8,0,9,12,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step246920 : Forces 13 101 12 [3,1,0,6,8,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step343073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343074⟩, True.intro⟩, True.intro⟩, step343075⟩, True.intro⟩, step343076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161909 : Forces 13 101 11 [3,1,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step246916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246917⟩, True.intro⟩, True.intro⟩, step246918⟩, True.intro⟩, step246919⟩, step246920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96860 : Forces 13 101 10 [3,1,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step161904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161905⟩, True.intro⟩, True.intro⟩, step161906⟩, True.intro⟩, step161907⟩, step161908⟩, step161909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161910 : Forces 13 101 11 [3,1,0,6,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step161911 : Forces 13 101 11 [3,1,10,6,8,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step246921 : Forces 13 101 12 [3,1,0,6,8,10,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step246922 : Forces 13 101 12 [3,1,11,6,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step343077 : Forces 13 101 13 [3,1,0,6,8,10,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343078 : Forces 13 101 13 [3,1,12,6,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step343079 : Forces 13 101 13 [3,1,0,6,8,10,11,9,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401044 : Forces 13 101 14 [3,1,0,6,8,10,11,9,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401045 : Forces 13 101 14 [3,1,13,6,8,10,11,9,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401046 : Forces 13 101 14 [3,1,0,6,8,10,11,9,13,12,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step343080 : Forces 13 101 13 [3,1,0,6,8,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step401044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246923 : Forces 13 101 12 [3,1,0,6,8,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343079⟩, step343080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343081 : Forces 13 101 13 [3,1,0,6,8,10,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343082 : Forces 13 101 13 [3,1,12,6,8,10,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step401047 : Forces 13 101 14 [3,1,0,6,8,10,12,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401048 : Forces 13 101 14 [3,1,13,6,8,10,12,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step401049 : Forces 13 101 14 [3,1,0,6,8,10,12,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step343083 : Forces 13 101 13 [3,1,0,6,8,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step401047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401050 : Forces 13 101 14 [3,1,0,6,8,10,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401051 : Forces 13 101 14 [3,1,13,6,8,10,0,9,11,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401052 : Forces 13 101 14 [3,1,0,6,8,10,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343084 : Forces 13 101 13 [3,1,0,6,8,10,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246924 : Forces 13 101 12 [3,1,0,6,8,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343083⟩, True.intro⟩, True.intro⟩, step343084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246925 : Forces 13 101 12 [3,1,0,6,8,10,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step161912 : Forces 13 101 11 [3,1,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step246921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246923⟩, True.intro⟩, step246924⟩, step246925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246926 : Forces 13 101 12 [3,1,0,6,8,0,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step246927 : Forces 13 101 12 [3,1,11,6,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step246928 : Forces 13 101 12 [3,1,0,6,8,11,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step343085 : Forces 13 101 13 [3,1,0,6,8,0,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343086 : Forces 13 101 13 [3,1,12,6,8,0,10,9,11,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step343087 : Forces 13 101 13 [3,1,0,6,8,12,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step343088 : Forces 13 101 13 [3,1,0,6,8,0,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step246929 : Forces 13 101 12 [3,1,0,6,8,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343086⟩, True.intro⟩, True.intro⟩, step343087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343089 : Forces 13 101 13 [3,1,0,6,8,0,10,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343090 : Forces 13 101 13 [3,1,12,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401053 : Forces 13 101 14 [3,1,0,6,8,12,10,9,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401054 : Forces 13 101 14 [3,1,13,6,8,12,10,9,0,11,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step401055 : Forces 13 101 14 [3,1,0,6,8,12,10,9,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step343091 : Forces 13 101 13 [3,1,0,6,8,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step401053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401056 : Forces 13 101 14 [3,1,0,6,8,0,10,9,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401057 : Forces 13 101 14 [3,1,13,6,8,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step401058 : Forces 13 101 14 [3,1,0,6,8,13,10,9,12,11,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343092 : Forces 13 101 13 [3,1,0,6,8,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step401056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401057⟩, True.intro⟩, True.intro⟩, step401058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246930 : Forces 13 101 12 [3,1,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step343089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343090⟩, True.intro⟩, True.intro⟩, step343091⟩, True.intro⟩, True.intro⟩, step343092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161913 : Forces 13 101 11 [3,1,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step246926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246927⟩, True.intro⟩, True.intro⟩, step246928⟩, True.intro⟩, True.intro⟩, step246929⟩, step246930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246931 : Forces 13 101 12 [3,1,0,6,8,0,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246932 : Forces 13 101 12 [3,1,11,6,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step246933 : Forces 13 101 12 [3,1,0,6,8,11,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step343093 : Forces 13 101 13 [3,1,0,6,8,0,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343094 : Forces 13 101 13 [3,1,12,6,8,0,11,9,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step343095 : Forces 13 101 13 [3,1,0,6,8,12,11,9,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step343096 : Forces 13 101 13 [3,1,0,6,8,0,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step246934 : Forces 13 101 12 [3,1,0,6,8,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step343093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343094⟩, True.intro⟩, True.intro⟩, step343095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343097 : Forces 13 101 13 [3,1,0,6,8,0,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step343098 : Forces 13 101 13 [3,1,12,6,8,0,0,9,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343099 : Forces 13 101 13 [3,1,0,6,8,12,0,9,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343100 : Forces 13 101 13 [3,1,0,6,8,0,12,9,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step246935 : Forces 13 101 12 [3,1,0,6,8,0,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step343097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343098⟩, True.intro⟩, True.intro⟩, step343099⟩, step343100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161914 : Forces 13 101 11 [3,1,0,6,8,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step246931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246932⟩, True.intro⟩, True.intro⟩, step246933⟩, step246934⟩, True.intro⟩, True.intro⟩, step246935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246936 : Forces 13 101 12 [3,1,0,6,8,0,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step246937 : Forces 13 101 12 [3,1,11,6,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step343101 : Forces 13 101 13 [3,1,0,6,8,11,0,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343102 : Forces 13 101 13 [3,1,12,6,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step401059 : Forces 13 101 14 [3,1,0,6,8,11,12,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401060 : Forces 13 101 14 [3,1,13,6,8,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401061 : Forces 13 101 14 [3,1,0,6,8,11,12,9,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343103 : Forces 13 101 13 [3,1,0,6,8,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step401059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401062 : Forces 13 101 14 [3,1,0,6,8,11,0,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401063 : Forces 13 101 14 [3,1,13,6,8,11,0,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401064 : Forces 13 101 14 [3,1,0,6,8,11,13,9,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step343104 : Forces 13 101 13 [3,1,0,6,8,11,0,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step401062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246938 : Forces 13 101 12 [3,1,0,6,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step343101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343103⟩, True.intro⟩, step343104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343105 : Forces 13 101 13 [3,1,0,6,8,0,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343106 : Forces 13 101 13 [3,1,12,6,8,0,11,9,0,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step343107 : Forces 13 101 13 [3,1,0,6,8,12,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step401065 : Forces 13 101 14 [3,1,0,6,8,0,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401066 : Forces 13 101 14 [3,1,13,6,8,0,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401067 : Forces 13 101 14 [3,1,0,6,8,13,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343108 : Forces 13 101 13 [3,1,0,6,8,0,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step401065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401066⟩, True.intro⟩, True.intro⟩, step401067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246939 : Forces 13 101 12 [3,1,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step343105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343106⟩, True.intro⟩, True.intro⟩, step343107⟩, True.intro⟩, True.intro⟩, step343108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343109 : Forces 13 101 13 [3,1,0,6,8,0,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step343110 : Forces 13 101 13 [3,1,12,6,8,0,0,9,11,10,5,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step343111 : Forces 13 101 13 [3,1,0,6,8,12,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343112 : Forces 13 101 13 [3,1,0,6,8,0,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step246940 : Forces 13 101 12 [3,1,0,6,8,0,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step343109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343110⟩, True.intro⟩, True.intro⟩, step343111⟩, step343112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161915 : Forces 13 101 11 [3,1,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step246936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246937⟩, True.intro⟩, True.intro⟩, step246938⟩, step246939⟩, True.intro⟩, step246940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96861 : Forces 13 101 10 [3,1,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step161910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161911⟩, True.intro⟩, True.intro⟩, step161912⟩, step161913⟩, True.intro⟩, step161914⟩, step161915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161916 : Forces 13 101 11 [3,1,0,6,8,0,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step161917 : Forces 13 101 11 [3,1,10,6,8,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step246941 : Forces 13 101 12 [3,1,0,6,8,10,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246942 : Forces 13 101 12 [3,1,11,6,8,10,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step343113 : Forces 13 101 13 [3,1,0,6,8,10,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343114 : Forces 13 101 13 [3,1,12,6,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step343115 : Forces 13 101 13 [3,1,0,6,8,10,11,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343116 : Forces 13 101 13 [3,1,0,6,8,10,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step246943 : Forces 13 101 12 [3,1,0,6,8,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343115⟩, True.intro⟩, step343116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343117 : Forces 13 101 13 [3,1,0,6,8,10,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343118 : Forces 13 101 13 [3,1,12,6,8,10,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step401068 : Forces 13 101 14 [3,1,0,6,8,10,12,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401069 : Forces 13 101 14 [3,1,13,6,8,10,12,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step401070 : Forces 13 101 14 [3,1,0,6,8,10,12,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step343119 : Forces 13 101 13 [3,1,0,6,8,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step401068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401071 : Forces 13 101 14 [3,1,0,6,8,10,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401072 : Forces 13 101 14 [3,1,13,6,8,10,0,11,9,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401073 : Forces 13 101 14 [3,1,0,6,8,10,13,11,9,12,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step343120 : Forces 13 101 13 [3,1,0,6,8,10,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step401071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246944 : Forces 13 101 12 [3,1,0,6,8,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343119⟩, True.intro⟩, True.intro⟩, step343120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246945 : Forces 13 101 12 [3,1,0,6,8,10,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step161918 : Forces 13 101 11 [3,1,0,6,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step246941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246943⟩, step246944⟩, True.intro⟩, step246945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246946 : Forces 13 101 12 [3,1,0,6,8,0,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246947 : Forces 13 101 12 [3,1,11,6,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step343121 : Forces 13 101 13 [3,1,0,6,8,11,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343122 : Forces 13 101 13 [3,1,12,6,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step343123 : Forces 13 101 13 [3,1,0,6,8,11,10,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343124 : Forces 13 101 13 [3,1,0,6,8,11,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step246948 : Forces 13 101 12 [3,1,0,6,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343123⟩, True.intro⟩, step343124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343125 : Forces 13 101 13 [3,1,0,6,8,0,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343126 : Forces 13 101 13 [3,1,12,6,8,0,10,11,9,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step343127 : Forces 13 101 13 [3,1,0,6,8,12,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step343128 : Forces 13 101 13 [3,1,0,6,8,0,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step246949 : Forces 13 101 12 [3,1,0,6,8,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343126⟩, True.intro⟩, True.intro⟩, step343127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343129 : Forces 13 101 13 [3,1,0,6,8,0,10,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343130 : Forces 13 101 13 [3,1,12,6,8,0,10,0,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343131 : Forces 13 101 13 [3,1,0,6,8,12,10,0,9,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step401074 : Forces 13 101 14 [3,1,0,6,8,0,10,12,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401075 : Forces 13 101 14 [3,1,13,6,8,0,10,12,9,11,5,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step401076 : Forces 13 101 14 [3,1,0,6,8,13,10,12,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step343132 : Forces 13 101 13 [3,1,0,6,8,0,10,12,9,11,5,2] [] Required := by
  refine splitGap ?_ step401074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401075⟩, True.intro⟩, True.intro⟩, step401076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246950 : Forces 13 101 12 [3,1,0,6,8,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step343129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343130⟩, True.intro⟩, True.intro⟩, step343131⟩, True.intro⟩, step343132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161919 : Forces 13 101 11 [3,1,0,6,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step246946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246947⟩, True.intro⟩, True.intro⟩, step246948⟩, True.intro⟩, step246949⟩, True.intro⟩, step246950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246951 : Forces 13 101 12 [3,1,0,6,8,0,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246952 : Forces 13 101 12 [3,1,11,6,8,0,0,10,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step246953 : Forces 13 101 12 [3,1,0,6,8,11,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step343133 : Forces 13 101 13 [3,1,0,6,8,0,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343134 : Forces 13 101 13 [3,1,12,6,8,0,11,10,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step401077 : Forces 13 101 14 [3,1,0,6,8,12,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401078 : Forces 13 101 14 [3,1,13,6,8,12,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step401079 : Forces 13 101 14 [3,1,0,6,8,12,11,10,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step343135 : Forces 13 101 13 [3,1,0,6,8,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343136 : Forces 13 101 13 [3,1,0,6,8,0,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step246954 : Forces 13 101 12 [3,1,0,6,8,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step343133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343134⟩, True.intro⟩, True.intro⟩, step343135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343137 : Forces 13 101 13 [3,1,0,6,8,0,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step343138 : Forces 13 101 13 [3,1,12,6,8,0,0,10,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343139 : Forces 13 101 13 [3,1,0,6,8,12,0,10,9,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step401080 : Forces 13 101 14 [3,1,0,6,8,0,12,10,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401081 : Forces 13 101 14 [3,1,13,6,8,0,12,10,9,11,5,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step401082 : Forces 13 101 14 [3,1,0,6,8,13,12,10,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step343140 : Forces 13 101 13 [3,1,0,6,8,0,12,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step401080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401081⟩, True.intro⟩, True.intro⟩, step401082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246955 : Forces 13 101 12 [3,1,0,6,8,0,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step343137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343138⟩, True.intro⟩, True.intro⟩, step343139⟩, step343140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161920 : Forces 13 101 11 [3,1,0,6,8,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step246951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246952⟩, True.intro⟩, True.intro⟩, step246953⟩, step246954⟩, True.intro⟩, True.intro⟩, step246955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246956 : Forces 13 101 12 [3,1,0,6,8,0,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step246957 : Forces 13 101 12 [3,1,11,6,8,0,0,0,9,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step246958 : Forces 13 101 12 [3,1,0,6,8,11,0,0,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step343141 : Forces 13 101 13 [3,1,0,6,8,0,11,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343142 : Forces 13 101 13 [3,1,12,6,8,0,11,0,9,10,5,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step343143 : Forces 13 101 13 [3,1,0,6,8,12,11,0,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step401083 : Forces 13 101 14 [3,1,0,6,8,0,11,12,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401084 : Forces 13 101 14 [3,1,13,6,8,0,11,12,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401085 : Forces 13 101 14 [3,1,0,6,8,13,11,12,9,10,5,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step343144 : Forces 13 101 13 [3,1,0,6,8,0,11,12,9,10,5,2] [] Required := by
  refine splitGap ?_ step401083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401084⟩, True.intro⟩, True.intro⟩, step401085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246959 : Forces 13 101 12 [3,1,0,6,8,0,11,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step343141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343142⟩, True.intro⟩, True.intro⟩, step343143⟩, True.intro⟩, step343144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246960 : Forces 13 101 12 [3,1,0,6,8,0,0,11,9,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step161921 : Forces 13 101 11 [3,1,0,6,8,0,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step246956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246957⟩, True.intro⟩, True.intro⟩, step246958⟩, step246959⟩, step246960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96862 : Forces 13 101 10 [3,1,0,6,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step161916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161917⟩, True.intro⟩, True.intro⟩, step161918⟩, step161919⟩, step161920⟩, True.intro⟩, step161921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96863 : Forces 13 101 10 [3,1,0,6,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step47193 : Forces 13 101 9 [3,1,0,6,8,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96858⟩, True.intro⟩, True.intro⟩, step96859⟩, step96860⟩, step96861⟩, step96862⟩, step96863⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
