import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17423 : Forces 13 101 8 [1,4,0,0,6,0,0,3,7,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2629231482a992628d34618830c2),(667,p 0xcb2629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step38799 : Forces 13 101 9 [1,4,0,0,6,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step81281 : Forces 13 101 10 [1,4,8,0,6,0,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81282 : Forces 13 101 10 [1,4,8,9,6,0,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step141891 : Forces 13 101 11 [1,4,8,0,6,9,0,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step141892 : Forces 13 101 11 [1,4,8,10,6,9,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step141893 : Forces 13 101 11 [1,4,8,0,6,9,10,3,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step141894 : Forces 13 101 11 [1,4,8,0,6,9,0,3,10,7,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step141895 : Forces 13 101 11 [1,4,8,0,6,9,0,3,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step81283 : Forces 13 101 10 [1,4,8,0,6,9,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step141891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141892⟩, True.intro⟩, True.intro⟩, step141893⟩, True.intro⟩, step141894⟩, True.intro⟩, step141895⟩, True.intro⟩
  decide +kernel

theorem step81284 : Forces 13 101 10 [1,4,8,0,6,0,9,3,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step81285 : Forces 13 101 10 [1,4,8,0,6,0,0,3,9,7,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step141896 : Forces 13 101 11 [1,4,8,0,6,0,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step141897 : Forces 13 101 11 [1,4,8,10,6,0,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step141898 : Forces 13 101 11 [1,4,8,0,6,10,0,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step141899 : Forces 13 101 11 [1,4,8,0,6,0,10,3,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step141900 : Forces 13 101 11 [1,4,8,0,6,0,0,3,10,7,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step81286 : Forces 13 101 10 [1,4,8,0,6,0,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step141896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141897⟩, True.intro⟩, step141898⟩, step141899⟩, True.intro⟩, step141900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38800 : Forces 13 101 9 [1,4,8,0,6,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81282⟩, True.intro⟩, step81283⟩, step81284⟩, True.intro⟩, step81285⟩, True.intro⟩, step81286⟩, True.intro⟩
  decide +kernel

theorem step81287 : Forces 13 101 10 [1,4,0,8,6,0,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81288 : Forces 13 101 10 [1,4,9,8,6,0,0,3,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step81289 : Forces 13 101 10 [1,4,0,8,6,9,0,3,0,7,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81290 : Forces 13 101 10 [1,4,0,8,6,0,9,3,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step81291 : Forces 13 101 10 [1,4,0,8,6,0,0,3,9,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4134c831439882c518828c2)] ?_
  decide +kernel

theorem step141901 : Forces 13 101 11 [1,4,0,8,6,0,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step141902 : Forces 13 101 11 [1,4,10,8,6,0,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step141903 : Forces 13 101 11 [1,4,0,8,6,10,0,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step313027 : Forces 13 101 13 [1,4,0,8,6,0,10,3,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313028 : Forces 13 101 13 [1,4,12,8,6,0,10,3,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step313029 : Forces 13 101 13 [1,4,0,8,6,12,10,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step313030 : Forces 13 101 13 [1,4,0,8,6,0,10,3,12,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step219815 : Forces 13 101 12 [1,4,0,8,6,0,10,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step313027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313028⟩, True.intro⟩, True.intro⟩, step313029⟩, True.intro⟩, True.intro⟩, step313030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141904 : Forces 13 101 11 [1,4,0,8,6,0,10,3,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step219815
  decide +kernel

theorem step141905 : Forces 13 101 11 [1,4,0,8,6,0,0,3,10,7,9,2] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step81292 : Forces 13 101 10 [1,4,0,8,6,0,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step141901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141902⟩, True.intro⟩, True.intro⟩, step141903⟩, step141904⟩, True.intro⟩, step141905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38801 : Forces 13 101 9 [1,4,0,8,6,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81288⟩, True.intro⟩, True.intro⟩, step81289⟩, step81290⟩, True.intro⟩, step81291⟩, True.intro⟩, step81292⟩, True.intro⟩
  decide +kernel

theorem step81293 : Forces 13 101 10 [1,4,0,0,6,8,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step81294 : Forces 13 101 10 [1,4,9,0,6,8,0,3,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step81295 : Forces 13 101 10 [1,4,0,9,6,8,0,3,0,7,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81296 : Forces 13 101 10 [1,4,0,0,6,8,9,3,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b515292812938d24318818c2),(1,p 0x64c5a8a92940d24318818c2)] ?_
  decide +kernel

theorem step81297 : Forces 13 101 10 [1,4,0,0,6,8,0,3,9,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step141906 : Forces 13 101 11 [1,4,0,0,6,8,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step141907 : Forces 13 101 11 [1,4,10,0,6,8,0,3,0,7,9,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step141908 : Forces 13 101 11 [1,4,0,10,6,8,0,3,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step141909 : Forces 13 101 11 [1,4,0,0,6,8,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step141910 : Forces 13 101 11 [1,4,0,0,6,8,0,3,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step81298 : Forces 13 101 10 [1,4,0,0,6,8,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step141906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141907⟩, step141908⟩, True.intro⟩, True.intro⟩, step141909⟩, True.intro⟩, step141910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38802 : Forces 13 101 9 [1,4,0,0,6,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81294⟩, step81295⟩, True.intro⟩, True.intro⟩, step81296⟩, True.intro⟩, step81297⟩, True.intro⟩, step81298⟩, True.intro⟩
  decide +kernel

theorem step81299 : Forces 13 101 10 [1,4,0,0,6,0,8,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step141911 : Forces 13 101 11 [1,4,9,0,6,0,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step141912 : Forces 13 101 11 [1,4,9,10,6,0,8,3,0,7,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a5250252722398a)] ?_
  decide +kernel

theorem step141913 : Forces 13 101 11 [1,4,9,0,6,10,8,3,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8a94940949c68a41842082102),(1,p 0x19316a2a52502527162106),(1,p 0x62d6)] ?_
  decide +kernel

theorem step141914 : Forces 13 101 11 [1,4,9,0,6,0,8,3,10,7,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step440079 : Forces 13 101 16 [1,4,9,0,6,0,8,3,0,7,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447567 : Forces 13 101 17 [1,4,9,15,6,0,8,3,0,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447568 : Forces 13 101 17 [1,4,9,15,6,16,8,3,0,7,10,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step447569 : Forces 13 101 17 [1,4,9,15,6,0,8,3,16,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440080 : Forces 13 101 16 [1,4,9,15,6,0,8,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step447567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447568⟩, True.intro⟩, True.intro⟩, step447569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447570 : Forces 13 101 17 [1,4,9,0,6,15,8,3,0,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447571 : Forces 13 101 17 [1,4,9,16,6,15,8,3,0,7,10,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step447572 : Forces 13 101 17 [1,4,9,0,6,15,8,3,16,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440081 : Forces 13 101 16 [1,4,9,0,6,15,8,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step447570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440082 : Forces 13 101 16 [1,4,9,0,6,0,8,3,15,7,10,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step421851 : Forces 13 101 15 [1,4,9,0,6,0,8,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step440079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440080⟩, True.intro⟩, step440081⟩, True.intro⟩, True.intro⟩, step440082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383724 : Forces 13 101 14 [1,4,9,0,6,0,8,3,0,7,10,2] [] Required := by
  refine advance 0 3 ?_ step421851
  decide +kernel

theorem step313031 : Forces 13 101 13 [1,4,9,0,6,0,8,3,0,7,10,2] [] Required := by
  refine advance 1 3 ?_ step383724
  decide +kernel

theorem step219816 : Forces 13 101 12 [1,4,9,0,6,0,8,3,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step313031
  decide +kernel

theorem step141915 : Forces 13 101 11 [1,4,9,0,6,0,8,3,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step219816
  decide +kernel

theorem step81300 : Forces 13 101 10 [1,4,9,0,6,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step141911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141912⟩, True.intro⟩, step141913⟩, True.intro⟩, True.intro⟩, step141914⟩, True.intro⟩, step141915⟩, True.intro⟩
  decide +kernel

theorem step141916 : Forces 13 101 11 [1,4,0,9,6,0,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141917 : Forces 13 101 11 [1,4,10,9,6,0,8,3,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step141918 : Forces 13 101 11 [1,4,0,9,6,10,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step141919 : Forces 13 101 11 [1,4,0,9,6,0,8,3,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383725 : Forces 13 101 14 [1,4,0,9,6,0,8,3,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383726 : Forces 13 101 14 [1,4,13,9,6,0,8,3,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step383727 : Forces 13 101 14 [1,4,0,9,6,13,8,3,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step383728 : Forces 13 101 14 [1,4,0,9,6,0,8,3,13,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step313032 : Forces 13 101 13 [1,4,0,9,6,0,8,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step383725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383726⟩, True.intro⟩, True.intro⟩, step383727⟩, True.intro⟩, True.intro⟩, step383728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219817 : Forces 13 101 12 [1,4,0,9,6,0,8,3,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step313032
  decide +kernel

theorem step141920 : Forces 13 101 11 [1,4,0,9,6,0,8,3,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step219817
  decide +kernel

theorem step81301 : Forces 13 101 10 [1,4,0,9,6,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step141916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141917⟩, True.intro⟩, True.intro⟩, step141918⟩, True.intro⟩, True.intro⟩, step141919⟩, True.intro⟩, step141920⟩, True.intro⟩
  decide +kernel

theorem step141921 : Forces 13 101 11 [1,4,0,0,6,9,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step141922 : Forces 13 101 11 [1,4,10,0,6,9,8,3,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step141923 : Forces 13 101 11 [1,4,0,10,6,9,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step141924 : Forces 13 101 11 [1,4,0,0,6,9,8,3,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step141925 : Forces 13 101 11 [1,4,0,0,6,9,8,3,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step81302 : Forces 13 101 10 [1,4,0,0,6,9,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step141921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141922⟩, step141923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141924⟩, True.intro⟩, step141925⟩, True.intro⟩
  decide +kernel

theorem step81303 : Forces 13 101 10 [1,4,0,0,6,0,8,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step81304 : Forces 13 101 10 [1,4,0,0,6,0,8,3,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38803 : Forces 13 101 9 [1,4,0,0,6,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81300⟩, step81301⟩, True.intro⟩, step81302⟩, True.intro⟩, True.intro⟩, step81303⟩, True.intro⟩, step81304⟩, True.intro⟩
  decide +kernel

theorem step38804 : Forces 13 101 9 [1,4,0,0,6,0,0,3,8,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step81305 : Forces 13 101 10 [1,4,0,0,6,0,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step81306 : Forces 13 101 10 [1,4,9,0,6,0,0,3,0,7,8,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step81307 : Forces 13 101 10 [1,4,0,9,6,0,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step81308 : Forces 13 101 10 [1,4,0,0,6,9,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step219818 : Forces 13 101 12 [1,4,0,0,6,0,9,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step219819 : Forces 13 101 12 [1,4,11,0,6,0,9,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step219820 : Forces 13 101 12 [1,4,0,11,6,0,9,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step219821 : Forces 13 101 12 [1,4,0,0,6,11,9,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step219822 : Forces 13 101 12 [1,4,0,0,6,0,9,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141926 : Forces 13 101 11 [1,4,0,0,6,0,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step219818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219819⟩, step219820⟩, True.intro⟩, step219821⟩, True.intro⟩, True.intro⟩, step219822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81309 : Forces 13 101 10 [1,4,0,0,6,0,9,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step141926
  decide +kernel

theorem step81310 : Forces 13 101 10 [1,4,0,0,6,0,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step38805 : Forces 13 101 9 [1,4,0,0,6,0,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step81305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81306⟩, step81307⟩, True.intro⟩, step81308⟩, step81309⟩, True.intro⟩, step81310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17424 : Forces 13 101 8 [1,4,0,0,6,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38800⟩, step38801⟩, True.intro⟩, step38802⟩, step38803⟩, True.intro⟩, step38804⟩, True.intro⟩, step38805⟩, True.intro⟩
  decide +kernel

theorem step38806 : Forces 13 101 9 [1,4,0,0,6,0,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step141927 : Forces 13 101 11 [1,4,8,0,6,0,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step141928 : Forces 13 101 11 [1,4,8,10,6,0,0,3,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step219823 : Forces 13 101 12 [1,4,8,0,6,10,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step219824 : Forces 13 101 12 [1,4,8,11,6,10,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step219825 : Forces 13 101 12 [1,4,8,0,6,10,11,3,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x154c94a02108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step219826 : Forces 13 101 12 [1,4,8,0,6,10,0,3,11,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step421852 : Forces 13 101 15 [1,4,8,0,6,10,0,3,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step421853 : Forces 13 101 15 [1,4,8,14,6,10,0,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step440083 : Forces 13 101 16 [1,4,8,0,6,10,14,3,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step440084 : Forces 13 101 16 [1,4,8,15,6,10,14,3,0,11,7,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step440085 : Forces 13 101 16 [1,4,8,0,6,10,14,3,15,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step421854 : Forces 13 101 15 [1,4,8,0,6,10,14,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step440083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440086 : Forces 13 101 16 [1,4,8,0,6,10,0,3,14,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step440087 : Forces 13 101 16 [1,4,8,15,6,10,0,3,14,11,7,2] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step440088 : Forces 13 101 16 [1,4,8,0,6,10,15,3,14,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step421855 : Forces 13 101 15 [1,4,8,0,6,10,0,3,14,11,7,2] [] Required := by
  refine splitGap ?_ step440086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440087⟩, True.intro⟩, True.intro⟩, step440088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383729 : Forces 13 101 14 [1,4,8,0,6,10,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step421852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421853⟩, True.intro⟩, True.intro⟩, step421854⟩, True.intro⟩, step421855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313033 : Forces 13 101 13 [1,4,8,0,6,10,0,3,0,11,7,2] [] Required := by
  refine advance 0 3 ?_ step383729
  decide +kernel

theorem step219827 : Forces 13 101 12 [1,4,8,0,6,10,0,3,0,11,7,2] [] Required := by
  refine advance 1 3 ?_ step313033
  decide +kernel

theorem step141929 : Forces 13 101 11 [1,4,8,0,6,10,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219824⟩, True.intro⟩, True.intro⟩, step219825⟩, True.intro⟩, step219826⟩, step219827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141930 : Forces 13 101 11 [1,4,8,0,6,0,10,3,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step141931 : Forces 13 101 11 [1,4,8,0,6,0,0,3,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step141932 : Forces 13 101 11 [1,4,8,0,6,0,0,3,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step81311 : Forces 13 101 10 [1,4,8,0,6,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step141927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141928⟩, True.intro⟩, step141929⟩, step141930⟩, True.intro⟩, step141931⟩, step141932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38807 : Forces 13 101 9 [1,4,8,0,6,0,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81311
  decide +kernel

theorem step141933 : Forces 13 101 11 [1,4,0,8,6,0,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step141934 : Forces 13 101 11 [1,4,10,8,6,0,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step219828 : Forces 13 101 12 [1,4,0,8,6,10,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step219829 : Forces 13 101 12 [1,4,11,8,6,10,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step219830 : Forces 13 101 12 [1,4,0,8,6,10,11,3,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step219831 : Forces 13 101 12 [1,4,0,8,6,10,0,3,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step313034 : Forces 13 101 13 [1,4,0,8,6,10,0,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313035 : Forces 13 101 13 [1,4,12,8,6,10,0,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step383730 : Forces 13 101 14 [1,4,0,8,6,10,12,3,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step383731 : Forces 13 101 14 [1,4,13,8,6,10,12,3,0,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step383732 : Forces 13 101 14 [1,4,0,8,6,10,12,3,13,11,7,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step313036 : Forces 13 101 13 [1,4,0,8,6,10,12,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step383730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383733 : Forces 13 101 14 [1,4,0,8,6,10,0,3,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step383734 : Forces 13 101 14 [1,4,13,8,6,10,0,3,12,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step383735 : Forces 13 101 14 [1,4,0,8,6,10,13,3,12,11,7,2] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step313037 : Forces 13 101 13 [1,4,0,8,6,10,0,3,12,11,7,2] [] Required := by
  refine splitGap ?_ step383733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219832 : Forces 13 101 12 [1,4,0,8,6,10,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step313034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313036⟩, True.intro⟩, step313037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141935 : Forces 13 101 11 [1,4,0,8,6,10,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219830⟩, True.intro⟩, step219831⟩, step219832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219833 : Forces 13 101 12 [1,4,0,8,6,0,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step219834 : Forces 13 101 12 [1,4,11,8,6,0,10,3,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x1954a4a04a4e4473143188),(1,p 0x65325281a318a),(1,p 0x154c94a0318c)] ?_
  decide +kernel

theorem step313038 : Forces 13 101 13 [1,4,0,8,6,11,10,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313039 : Forces 13 101 13 [1,4,12,8,6,11,10,3,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step313040 : Forces 13 101 13 [1,4,0,8,6,11,10,3,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step313041 : Forces 13 101 13 [1,4,0,8,6,11,10,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step219835 : Forces 13 101 12 [1,4,0,8,6,11,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313040⟩, step313041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219836 : Forces 13 101 12 [1,4,0,8,6,0,10,3,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step313042 : Forces 13 101 13 [1,4,0,8,6,0,10,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313043 : Forces 13 101 13 [1,4,12,8,6,0,10,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step313044 : Forces 13 101 13 [1,4,0,8,6,12,10,3,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step313045 : Forces 13 101 13 [1,4,0,8,6,0,10,3,12,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219837 : Forces 13 101 12 [1,4,0,8,6,0,10,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step313042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313043⟩, True.intro⟩, True.intro⟩, step313044⟩, True.intro⟩, True.intro⟩, step313045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141936 : Forces 13 101 11 [1,4,0,8,6,0,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219834⟩, True.intro⟩, True.intro⟩, step219835⟩, True.intro⟩, True.intro⟩, step219836⟩, step219837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219838 : Forces 13 101 12 [1,4,0,8,6,0,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step219839 : Forces 13 101 12 [1,4,11,8,6,0,0,3,10,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d4914a4134463143188),(1428,p 0x294a22318c)] ?_
  decide +kernel

theorem step313046 : Forces 13 101 13 [1,4,0,8,6,11,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313047 : Forces 13 101 13 [1,4,12,8,6,11,0,3,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step313048 : Forces 13 101 13 [1,4,0,8,6,11,12,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step313049 : Forces 13 101 13 [1,4,0,8,6,11,0,3,10,12,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step219840 : Forces 13 101 12 [1,4,0,8,6,11,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313048⟩, True.intro⟩, True.intro⟩, step313049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219841 : Forces 13 101 12 [1,4,0,8,6,0,11,3,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step219842 : Forces 13 101 12 [1,4,0,8,6,0,0,3,10,11,7,2] [] Required := by
  refine priced 10000 [(741,p 0x154c831439882c518828c2),(370,p 0x1344831431882c518828c2)] ?_
  decide +kernel

theorem step141937 : Forces 13 101 11 [1,4,0,8,6,0,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step219838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219839⟩, True.intro⟩, True.intro⟩, step219840⟩, step219841⟩, True.intro⟩, True.intro⟩, step219842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219843 : Forces 13 101 12 [1,4,0,8,6,0,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step219844 : Forces 13 101 12 [1,4,11,8,6,0,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step219845 : Forces 13 101 12 [1,4,0,8,6,11,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step219846 : Forces 13 101 12 [1,4,0,8,6,0,11,3,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step219847 : Forces 13 101 12 [1,4,0,8,6,0,0,3,11,10,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step141938 : Forces 13 101 11 [1,4,0,8,6,0,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step219843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219844⟩, True.intro⟩, True.intro⟩, step219845⟩, step219846⟩, True.intro⟩, step219847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81312 : Forces 13 101 10 [1,4,0,8,6,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step141933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141934⟩, True.intro⟩, True.intro⟩, step141935⟩, step141936⟩, True.intro⟩, step141937⟩, step141938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38808 : Forces 13 101 9 [1,4,0,8,6,0,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81312
  decide +kernel

theorem step141939 : Forces 13 101 11 [1,4,0,0,6,8,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step141940 : Forces 13 101 11 [1,4,10,0,6,8,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step219848 : Forces 13 101 12 [1,4,0,10,6,8,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step219849 : Forces 13 101 12 [1,4,11,10,6,8,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step219850 : Forces 13 101 12 [1,4,0,10,6,8,11,3,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step219851 : Forces 13 101 12 [1,4,0,10,6,8,0,3,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step313050 : Forces 13 101 13 [1,4,0,10,6,8,0,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313051 : Forces 13 101 13 [1,4,12,10,6,8,0,3,0,11,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step313052 : Forces 13 101 13 [1,4,0,10,6,8,12,3,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step383736 : Forces 13 101 14 [1,4,0,10,6,8,0,3,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step383737 : Forces 13 101 14 [1,4,13,10,6,8,0,3,12,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step383738 : Forces 13 101 14 [1,4,0,10,6,8,13,3,12,11,7,2] [] Required := by
  refine collision 4 8 8 11 30 ?_
  decide +kernel

theorem step313053 : Forces 13 101 13 [1,4,0,10,6,8,0,3,12,11,7,2] [] Required := by
  refine splitGap ?_ step383736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219852 : Forces 13 101 12 [1,4,0,10,6,8,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step313050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313052⟩, True.intro⟩, step313053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141941 : Forces 13 101 11 [1,4,0,10,6,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219850⟩, True.intro⟩, step219851⟩, step219852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219853 : Forces 13 101 12 [1,4,0,0,6,8,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step219854 : Forces 13 101 12 [1,4,11,0,6,8,10,3,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step313054 : Forces 13 101 13 [1,4,0,11,6,8,10,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313055 : Forces 13 101 13 [1,4,12,11,6,8,10,3,0,0,7,2] [] Required := by
  refine collision 1 4 4 8 27 ?_
  decide +kernel

theorem step313056 : Forces 13 101 13 [1,4,0,11,6,8,10,3,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step313057 : Forces 13 101 13 [1,4,0,11,6,8,10,3,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step219855 : Forces 13 101 12 [1,4,0,11,6,8,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313056⟩, step313057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219856 : Forces 13 101 12 [1,4,0,0,6,8,10,3,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step219857 : Forces 13 101 12 [1,4,0,0,6,8,10,3,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step141942 : Forces 13 101 11 [1,4,0,0,6,8,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219854⟩, step219855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219856⟩, step219857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219858 : Forces 13 101 12 [1,4,0,0,6,8,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step313058 : Forces 13 101 13 [1,4,11,0,6,8,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step313059 : Forces 13 101 13 [1,4,11,12,6,8,0,3,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step313060 : Forces 13 101 13 [1,4,11,0,6,8,12,3,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step450062 : Forces 13 101 18 [1,4,11,0,6,8,0,3,10,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450063 : Forces 13 101 18 [1,4,11,17,6,8,0,3,10,12,7,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step450064 : Forces 13 101 18 [1,4,11,0,6,8,17,3,10,12,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step447573 : Forces 13 101 17 [1,4,11,0,6,8,0,3,10,12,7,2] [] Required := by
  refine splitGap ?_ step450062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450063⟩, True.intro⟩, True.intro⟩, step450064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440089 : Forces 13 101 16 [1,4,11,0,6,8,0,3,10,12,7,2] [] Required := by
  refine advance 0 3 ?_ step447573
  decide +kernel

theorem step421856 : Forces 13 101 15 [1,4,11,0,6,8,0,3,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step440089
  decide +kernel

theorem step383739 : Forces 13 101 14 [1,4,11,0,6,8,0,3,10,12,7,2] [] Required := by
  refine advance 4 6 ?_ step421856
  decide +kernel

theorem step313061 : Forces 13 101 13 [1,4,11,0,6,8,0,3,10,12,7,2] [] Required := by
  refine advance 7 9 ?_ step383739
  decide +kernel

theorem step219859 : Forces 13 101 12 [1,4,11,0,6,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313059⟩, True.intro⟩, True.intro⟩, step313060⟩, True.intro⟩, True.intro⟩, step313061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313062 : Forces 13 101 13 [1,4,0,11,6,8,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313063 : Forces 13 101 13 [1,4,12,11,6,8,0,3,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step313064 : Forces 13 101 13 [1,4,0,11,6,8,12,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step313065 : Forces 13 101 13 [1,4,0,11,6,8,0,3,10,12,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step219860 : Forces 13 101 12 [1,4,0,11,6,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313064⟩, True.intro⟩, True.intro⟩, step313065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219861 : Forces 13 101 12 [1,4,0,0,6,8,11,3,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step313066 : Forces 13 101 13 [1,4,0,0,6,8,0,3,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step440090 : Forces 13 101 16 [1,4,12,0,6,8,0,3,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step440091 : Forces 13 101 16 [1,4,12,15,6,8,0,3,10,11,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step440092 : Forces 13 101 16 [1,4,12,0,6,8,15,3,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step421857 : Forces 13 101 15 [1,4,12,0,6,8,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step440090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440091⟩, True.intro⟩, True.intro⟩, step440092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383740 : Forces 13 101 14 [1,4,12,0,6,8,0,3,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step421857
  decide +kernel

theorem step313067 : Forces 13 101 13 [1,4,12,0,6,8,0,3,10,11,7,2] [] Required := by
  refine advance 7 9 ?_ step383740
  decide +kernel

theorem step313068 : Forces 13 101 13 [1,4,0,12,6,8,0,3,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step313069 : Forces 13 101 13 [1,4,0,0,6,8,12,3,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step219862 : Forces 13 101 12 [1,4,0,0,6,8,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step313066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313067⟩, step313068⟩, True.intro⟩, True.intro⟩, step313069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141943 : Forces 13 101 11 [1,4,0,0,6,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step219858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219859⟩, step219860⟩, True.intro⟩, True.intro⟩, step219861⟩, True.intro⟩, True.intro⟩, step219862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219863 : Forces 13 101 12 [1,4,0,0,6,8,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step313070 : Forces 13 101 13 [1,4,11,0,6,8,0,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383741 : Forces 13 101 14 [1,4,11,12,6,8,0,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step383742 : Forces 13 101 14 [1,4,11,12,6,8,13,3,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step383743 : Forces 13 101 14 [1,4,11,12,6,8,0,3,13,10,7,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step313071 : Forces 13 101 13 [1,4,11,12,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step383741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383742⟩, True.intro⟩, step383743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313072 : Forces 13 101 13 [1,4,11,0,6,8,12,3,0,10,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313073 : Forces 13 101 13 [1,4,11,0,6,8,0,3,12,10,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step219864 : Forces 13 101 12 [1,4,11,0,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step313070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313071⟩, True.intro⟩, True.intro⟩, step313072⟩, True.intro⟩, step313073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219865 : Forces 13 101 12 [1,4,0,11,6,8,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step219866 : Forces 13 101 12 [1,4,0,0,6,8,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step219867 : Forces 13 101 12 [1,4,0,0,6,8,0,3,11,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step141944 : Forces 13 101 11 [1,4,0,0,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step219863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219864⟩, step219865⟩, True.intro⟩, True.intro⟩, step219866⟩, True.intro⟩, step219867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81313 : Forces 13 101 10 [1,4,0,0,6,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step141939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141940⟩, step141941⟩, True.intro⟩, True.intro⟩, step141942⟩, True.intro⟩, step141943⟩, step141944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38809 : Forces 13 101 9 [1,4,0,0,6,8,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81313
  decide +kernel

end Pure13L101
