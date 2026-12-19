import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44150 : Forces 13 101 9 [2,1,0,0,0,0,6,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step44151 : Forces 13 101 9 [2,1,8,0,0,0,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154578 : Forces 13 101 11 [2,1,0,8,0,0,6,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154579 : Forces 13 101 11 [2,1,10,8,0,0,6,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step236278 : Forces 13 101 12 [2,1,0,8,10,0,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236279 : Forces 13 101 12 [2,1,11,8,10,0,6,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step331878 : Forces 13 101 13 [2,1,0,8,10,11,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331879 : Forces 13 101 13 [2,1,12,8,10,11,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step331880 : Forces 13 101 13 [2,1,0,8,10,11,6,7,12,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331881 : Forces 13 101 13 [2,1,0,8,10,11,6,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236280 : Forces 13 101 12 [2,1,0,8,10,11,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331880⟩, step331881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236281 : Forces 13 101 12 [2,1,0,8,10,0,6,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331882 : Forces 13 101 13 [2,1,0,8,10,0,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331883 : Forces 13 101 13 [2,1,12,8,10,0,6,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331884 : Forces 13 101 13 [2,1,0,8,10,12,6,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step331885 : Forces 13 101 13 [2,1,0,8,10,0,6,7,12,11,4,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step236282 : Forces 13 101 12 [2,1,0,8,10,0,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331883⟩, True.intro⟩, True.intro⟩, step331884⟩, True.intro⟩, True.intro⟩, step331885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154580 : Forces 13 101 11 [2,1,0,8,10,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step236278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236279⟩, True.intro⟩, True.intro⟩, step236280⟩, True.intro⟩, True.intro⟩, step236281⟩, step236282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236283 : Forces 13 101 12 [2,1,0,8,0,10,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236284 : Forces 13 101 12 [2,1,11,8,0,10,6,7,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step331886 : Forces 13 101 13 [2,1,0,8,11,10,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331887 : Forces 13 101 13 [2,1,12,8,11,10,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step331888 : Forces 13 101 13 [2,1,0,8,11,10,6,7,12,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331889 : Forces 13 101 13 [2,1,0,8,11,10,6,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236285 : Forces 13 101 12 [2,1,0,8,11,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331888⟩, step331889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331890 : Forces 13 101 13 [2,1,0,8,0,10,6,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331891 : Forces 13 101 13 [2,1,12,8,0,10,6,7,11,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step331892 : Forces 13 101 13 [2,1,0,8,12,10,6,7,11,0,4,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step331893 : Forces 13 101 13 [2,1,0,8,0,10,6,7,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236286 : Forces 13 101 12 [2,1,0,8,0,10,6,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step331890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331891⟩, True.intro⟩, step331892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331894 : Forces 13 101 13 [2,1,0,8,0,10,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331895 : Forces 13 101 13 [2,1,12,8,0,10,6,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331896 : Forces 13 101 13 [2,1,0,8,12,10,6,7,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331897 : Forces 13 101 13 [2,1,0,8,0,10,6,7,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step236287 : Forces 13 101 12 [2,1,0,8,0,10,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331895⟩, True.intro⟩, step331896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154581 : Forces 13 101 11 [2,1,0,8,0,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step236283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236284⟩, True.intro⟩, step236285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236286⟩, step236287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154582 : Forces 13 101 11 [2,1,0,8,0,0,6,7,10,0,4,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40b51c9a239482c518828c2),(2,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step236288 : Forces 13 101 12 [2,1,0,8,0,0,6,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step236289 : Forces 13 101 12 [2,1,11,8,0,0,6,7,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step236290 : Forces 13 101 12 [2,1,0,8,11,0,6,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step331898 : Forces 13 101 13 [2,1,0,8,0,11,6,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331899 : Forces 13 101 13 [2,1,12,8,0,11,6,7,0,10,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step443150 : Forces 13 101 16 [2,1,0,8,12,11,6,7,0,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443151 : Forces 13 101 16 [2,1,15,8,12,11,6,7,0,10,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step443152 : Forces 13 101 16 [2,1,0,8,12,11,6,7,15,10,4,5] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step428895 : Forces 13 101 15 [2,1,0,8,12,11,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step443150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395559 : Forces 13 101 14 [2,1,0,8,12,11,6,7,0,10,4,5] [] Required := by
  refine advance 9 11 ?_ step428895
  decide +kernel

theorem step331900 : Forces 13 101 13 [2,1,0,8,12,11,6,7,0,10,4,5] [] Required := by
  refine advance 6 8 ?_ step395559
  decide +kernel

theorem step331901 : Forces 13 101 13 [2,1,0,8,0,11,6,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step236291 : Forces 13 101 12 [2,1,0,8,0,11,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step331898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331899⟩, True.intro⟩, step331900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236292 : Forces 13 101 12 [2,1,0,8,0,0,6,7,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154583 : Forces 13 101 11 [2,1,0,8,0,0,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step236288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236289⟩, True.intro⟩, step236290⟩, step236291⟩, True.intro⟩, True.intro⟩, step236292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91215 : Forces 13 101 10 [2,1,0,8,0,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154579⟩, True.intro⟩, step154580⟩, step154581⟩, True.intro⟩, True.intro⟩, step154582⟩, step154583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44152 : Forces 13 101 9 [2,1,0,8,0,0,6,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91215
  decide +kernel

theorem step154584 : Forces 13 101 11 [2,1,0,0,8,0,6,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step154585 : Forces 13 101 11 [2,1,10,0,8,0,6,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step236293 : Forces 13 101 12 [2,1,0,10,8,0,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236294 : Forces 13 101 12 [2,1,11,10,8,0,6,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step331902 : Forces 13 101 13 [2,1,0,10,8,11,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331903 : Forces 13 101 13 [2,1,12,10,8,11,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step331904 : Forces 13 101 13 [2,1,0,10,8,11,6,7,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step428896 : Forces 13 101 15 [2,1,0,10,8,11,6,7,0,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428897 : Forces 13 101 15 [2,1,14,10,8,11,6,7,0,12,4,5] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step428898 : Forces 13 101 15 [2,1,0,10,8,11,6,7,14,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step395560 : Forces 13 101 14 [2,1,0,10,8,11,6,7,0,12,4,5] [] Required := by
  refine splitGap ?_ step428896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331905 : Forces 13 101 13 [2,1,0,10,8,11,6,7,0,12,4,5] [] Required := by
  refine advance 6 8 ?_ step395560
  decide +kernel

theorem step236295 : Forces 13 101 12 [2,1,0,10,8,11,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331904⟩, step331905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236296 : Forces 13 101 12 [2,1,0,10,8,0,6,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331906 : Forces 13 101 13 [2,1,0,10,8,0,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331907 : Forces 13 101 13 [2,1,12,10,8,0,6,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331908 : Forces 13 101 13 [2,1,0,10,8,12,6,7,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step331909 : Forces 13 101 13 [2,1,0,10,8,0,6,7,12,11,4,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step236297 : Forces 13 101 12 [2,1,0,10,8,0,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331907⟩, True.intro⟩, True.intro⟩, step331908⟩, True.intro⟩, True.intro⟩, step331909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154586 : Forces 13 101 11 [2,1,0,10,8,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step236293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236294⟩, True.intro⟩, True.intro⟩, step236295⟩, True.intro⟩, True.intro⟩, step236296⟩, step236297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236298 : Forces 13 101 12 [2,1,0,0,8,10,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236299 : Forces 13 101 12 [2,1,11,0,8,10,6,7,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step331910 : Forces 13 101 13 [2,1,0,11,8,10,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331911 : Forces 13 101 13 [2,1,12,11,8,10,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step331912 : Forces 13 101 13 [2,1,0,11,8,10,6,7,12,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331913 : Forces 13 101 13 [2,1,0,11,8,10,6,7,0,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236300 : Forces 13 101 12 [2,1,0,11,8,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331912⟩, step331913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236301 : Forces 13 101 12 [2,1,0,0,8,10,6,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236302 : Forces 13 101 12 [2,1,0,0,8,10,6,7,0,11,4,5] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step154587 : Forces 13 101 11 [2,1,0,0,8,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step236298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236299⟩, step236300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236301⟩, step236302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236303 : Forces 13 101 12 [2,1,0,0,8,0,6,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step236304 : Forces 13 101 12 [2,1,11,0,8,0,6,7,10,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x16a5063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step236305 : Forces 13 101 12 [2,1,0,11,8,0,6,7,10,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step236306 : Forces 13 101 12 [2,1,0,0,8,11,6,7,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236307 : Forces 13 101 12 [2,1,0,0,8,0,6,7,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154588 : Forces 13 101 11 [2,1,0,0,8,0,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step236303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236304⟩, step236305⟩, True.intro⟩, step236306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236308 : Forces 13 101 12 [2,1,0,0,8,0,6,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step236309 : Forces 13 101 12 [2,1,11,0,8,0,6,7,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236310 : Forces 13 101 12 [2,1,0,11,8,0,6,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step236311 : Forces 13 101 12 [2,1,0,0,8,11,6,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step236312 : Forces 13 101 12 [2,1,0,0,8,0,6,7,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154589 : Forces 13 101 11 [2,1,0,0,8,0,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step236308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236309⟩, step236310⟩, True.intro⟩, step236311⟩, True.intro⟩, True.intro⟩, step236312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91216 : Forces 13 101 10 [2,1,0,0,8,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154585⟩, step154586⟩, True.intro⟩, step154587⟩, True.intro⟩, True.intro⟩, step154588⟩, step154589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44153 : Forces 13 101 9 [2,1,0,0,8,0,6,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91216
  decide +kernel

theorem step154590 : Forces 13 101 11 [2,1,0,0,0,8,6,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step154591 : Forces 13 101 11 [2,1,10,0,0,8,6,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step236313 : Forces 13 101 12 [2,1,0,10,0,8,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236314 : Forces 13 101 12 [2,1,11,10,0,8,6,7,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step236315 : Forces 13 101 12 [2,1,0,10,11,8,6,7,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step331914 : Forces 13 101 13 [2,1,0,10,0,8,6,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331915 : Forces 13 101 13 [2,1,12,10,0,8,6,7,11,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step331916 : Forces 13 101 13 [2,1,0,10,12,8,6,7,11,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331917 : Forces 13 101 13 [2,1,0,10,0,8,6,7,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step236316 : Forces 13 101 12 [2,1,0,10,0,8,6,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step331914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331915⟩, True.intro⟩, step331916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331918 : Forces 13 101 13 [2,1,0,10,0,8,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331919 : Forces 13 101 13 [2,1,12,10,0,8,6,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331920 : Forces 13 101 13 [2,1,0,10,12,8,6,7,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step331921 : Forces 13 101 13 [2,1,0,10,0,8,6,7,12,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step236317 : Forces 13 101 12 [2,1,0,10,0,8,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331919⟩, True.intro⟩, step331920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154592 : Forces 13 101 11 [2,1,0,10,0,8,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step236313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236314⟩, True.intro⟩, step236315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236316⟩, step236317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236318 : Forces 13 101 12 [2,1,0,0,10,8,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236319 : Forces 13 101 12 [2,1,11,0,10,8,6,7,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step236320 : Forces 13 101 12 [2,1,0,11,10,8,6,7,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step236321 : Forces 13 101 12 [2,1,0,0,10,8,6,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236322 : Forces 13 101 12 [2,1,0,0,10,8,6,7,0,11,4,5] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step154593 : Forces 13 101 11 [2,1,0,0,10,8,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step236318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236319⟩, step236320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236321⟩, step236322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154594 : Forces 13 101 11 [2,1,0,0,0,8,6,7,10,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x325a9244d24418820c2)] ?_
  decide +kernel

theorem step154595 : Forces 13 101 11 [2,1,0,0,0,8,6,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91217 : Forces 13 101 10 [2,1,0,0,0,8,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154591⟩, step154592⟩, step154593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154594⟩, step154595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44154 : Forces 13 101 9 [2,1,0,0,0,8,6,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91217
  decide +kernel

theorem step44155 : Forces 13 101 9 [2,1,0,0,0,0,6,7,8,0,4,5] [] Required := by
  refine priced 9999 [(833,p 0x326292314816a3934cf2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step44156 : Forces 13 101 9 [2,1,0,0,0,0,6,7,0,8,4,5] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(370,p 0x12948f2cb1c318818c2),(741,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step19677 : Forces 13 101 8 [2,1,0,0,0,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step44150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44151⟩, step44152⟩, step44153⟩, step44154⟩, True.intro⟩, True.intro⟩, step44155⟩, step44156⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
