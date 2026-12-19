import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step55710 : Forces 13 101 10 [1,5,0,2,0,0,8,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55711 : Forces 13 101 10 [1,5,9,2,0,0,8,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step55712 : Forces 13 101 10 [1,5,0,2,9,0,8,0,0,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0x32cae4a0e44831441882c518828c2),(555,p 0x32cae4a0e44731439882c518828c2),(1111,p 0x154c8420318c)] ?_
  decide +kernel

theorem step107512 : Forces 13 101 11 [1,5,0,2,0,9,8,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107513 : Forces 13 101 11 [1,5,10,2,0,9,8,0,0,0,3,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step107514 : Forces 13 101 11 [1,5,0,2,10,9,8,0,0,0,3,4] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step173752 : Forces 13 101 12 [1,5,0,2,0,9,8,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173753 : Forces 13 101 12 [1,5,11,2,0,9,8,10,0,0,3,4] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262016 : Forces 13 101 13 [1,5,0,2,11,9,8,10,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262017 : Forces 13 101 13 [1,5,12,2,11,9,8,10,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step262018 : Forces 13 101 13 [1,5,0,2,11,9,8,10,12,0,3,4] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step405898 : Forces 13 101 15 [1,5,0,2,11,9,8,10,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405899 : Forces 13 101 15 [1,5,14,2,11,9,8,10,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step444775 : Forces 13 101 17 [1,5,0,2,11,9,8,10,14,12,3,4] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444776 : Forces 13 101 17 [1,5,16,2,11,9,8,10,14,12,3,4] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step432972 : Forces 13 101 16 [1,5,0,2,11,9,8,10,14,12,3,4] [] Required := by
  refine splitGap ?_ step444775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405900 : Forces 13 101 15 [1,5,0,2,11,9,8,10,14,12,3,4] [] Required := by
  refine advance 9 11 ?_ step432972
  decide +kernel

theorem step353011 : Forces 13 101 14 [1,5,0,2,11,9,8,10,0,12,3,4] [] Required := by
  refine splitGap ?_ step405898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262019 : Forces 13 101 13 [1,5,0,2,11,9,8,10,0,12,3,4] [] Required := by
  refine advance 3 5 ?_ step353011
  decide +kernel

theorem step173754 : Forces 13 101 12 [1,5,0,2,11,9,8,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step262016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262018⟩, step262019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262020 : Forces 13 101 13 [1,5,0,2,0,9,8,10,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262021 : Forces 13 101 13 [1,5,12,2,0,9,8,10,11,0,3,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step262022 : Forces 13 101 13 [1,5,0,2,12,9,8,10,11,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step353012 : Forces 13 101 14 [1,5,0,2,0,9,8,10,11,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353013 : Forces 13 101 14 [1,5,13,2,0,9,8,10,11,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353014 : Forces 13 101 14 [1,5,0,2,13,9,8,10,11,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step262023 : Forces 13 101 13 [1,5,0,2,0,9,8,10,11,12,3,4] [] Required := by
  refine splitGap ?_ step353012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353013⟩, True.intro⟩, step353014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173755 : Forces 13 101 12 [1,5,0,2,0,9,8,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step262020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262021⟩, True.intro⟩, step262022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173756 : Forces 13 101 12 [1,5,0,2,0,9,8,10,0,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step107515 : Forces 13 101 11 [1,5,0,2,0,9,8,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step173752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173753⟩, True.intro⟩, step173754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173755⟩, step173756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173757 : Forces 13 101 12 [1,5,0,2,0,9,8,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173758 : Forces 13 101 12 [1,5,11,2,0,9,8,0,10,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step262024 : Forces 13 101 13 [1,5,0,2,11,9,8,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262025 : Forces 13 101 13 [1,5,12,2,11,9,8,0,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step262026 : Forces 13 101 13 [1,5,0,2,11,9,8,12,10,0,3,4] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step262027 : Forces 13 101 13 [1,5,0,2,11,9,8,0,10,12,3,4] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step173759 : Forces 13 101 12 [1,5,0,2,11,9,8,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step262024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262026⟩, True.intro⟩, step262027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262028 : Forces 13 101 13 [1,5,0,2,0,9,8,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262029 : Forces 13 101 13 [1,5,12,2,0,9,8,11,10,0,3,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step262030 : Forces 13 101 13 [1,5,0,2,12,9,8,11,10,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262031 : Forces 13 101 13 [1,5,0,2,0,9,8,11,10,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173760 : Forces 13 101 12 [1,5,0,2,0,9,8,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step262028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262029⟩, True.intro⟩, step262030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262032 : Forces 13 101 13 [1,5,0,2,0,9,8,0,10,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262033 : Forces 13 101 13 [1,5,12,2,0,9,8,0,10,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262034 : Forces 13 101 13 [1,5,0,2,12,9,8,0,10,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353015 : Forces 13 101 14 [1,5,0,2,0,9,8,12,10,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353016 : Forces 13 101 14 [1,5,13,2,0,9,8,12,10,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353017 : Forces 13 101 14 [1,5,0,2,13,9,8,12,10,11,3,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step262035 : Forces 13 101 13 [1,5,0,2,0,9,8,12,10,11,3,4] [] Required := by
  refine splitGap ?_ step353015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353016⟩, True.intro⟩, step353017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173761 : Forces 13 101 12 [1,5,0,2,0,9,8,0,10,11,3,4] [] Required := by
  refine splitGap ?_ step262032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262033⟩, True.intro⟩, step262034⟩, True.intro⟩, True.intro⟩, step262035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107516 : Forces 13 101 11 [1,5,0,2,0,9,8,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step173757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173758⟩, True.intro⟩, step173759⟩, True.intro⟩, True.intro⟩, step173760⟩, True.intro⟩, step173761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107517 : Forces 13 101 11 [1,5,0,2,0,9,8,0,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55713 : Forces 13 101 10 [1,5,0,2,0,9,8,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step107512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107513⟩, True.intro⟩, step107514⟩, True.intro⟩, True.intro⟩, step107515⟩, step107516⟩, step107517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107518 : Forces 13 101 11 [1,5,0,2,0,0,8,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107519 : Forces 13 101 11 [1,5,10,2,0,0,8,9,0,0,3,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step173762 : Forces 13 101 12 [1,5,0,2,10,0,8,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step173763 : Forces 13 101 12 [1,5,11,2,10,0,8,9,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step353018 : Forces 13 101 14 [1,5,0,2,10,11,8,9,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step353019 : Forces 13 101 14 [1,5,13,2,10,11,8,9,0,0,3,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step353020 : Forces 13 101 14 [1,5,0,2,10,11,8,9,13,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step405901 : Forces 13 101 15 [1,5,0,2,10,11,8,9,0,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405902 : Forces 13 101 15 [1,5,14,2,10,11,8,9,0,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step405903 : Forces 13 101 15 [1,5,0,2,10,11,8,9,14,13,3,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step353021 : Forces 13 101 14 [1,5,0,2,10,11,8,9,0,13,3,4] [] Required := by
  refine splitGap ?_ step405901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262036 : Forces 13 101 13 [1,5,0,2,10,11,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step353018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353020⟩, step353021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173764 : Forces 13 101 12 [1,5,0,2,10,11,8,9,0,0,3,4] [] Required := by
  refine advance 3 5 ?_ step262036
  decide +kernel

theorem step173765 : Forces 13 101 12 [1,5,0,2,10,0,8,9,11,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step353022 : Forces 13 101 14 [1,5,0,2,10,0,8,9,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353023 : Forces 13 101 14 [1,5,13,2,10,0,8,9,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step432973 : Forces 13 101 16 [1,5,0,2,10,13,8,9,0,11,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432974 : Forces 13 101 16 [1,5,15,2,10,13,8,9,0,11,3,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step432975 : Forces 13 101 16 [1,5,0,2,10,13,8,9,15,11,3,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step405904 : Forces 13 101 15 [1,5,0,2,10,13,8,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step432973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353024 : Forces 13 101 14 [1,5,0,2,10,13,8,9,0,11,3,4] [] Required := by
  refine advance 9 11 ?_ step405904
  decide +kernel

theorem step353025 : Forces 13 101 14 [1,5,0,2,10,0,8,9,13,11,3,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step262037 : Forces 13 101 13 [1,5,0,2,10,0,8,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step353022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353023⟩, True.intro⟩, True.intro⟩, step353024⟩, True.intro⟩, True.intro⟩, step353025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173766 : Forces 13 101 12 [1,5,0,2,10,0,8,9,0,11,3,4] [] Required := by
  refine advance 3 5 ?_ step262037
  decide +kernel

theorem step107520 : Forces 13 101 11 [1,5,0,2,10,0,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step173762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173763⟩, True.intro⟩, True.intro⟩, step173764⟩, True.intro⟩, True.intro⟩, step173765⟩, step173766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173767 : Forces 13 101 12 [1,5,0,2,0,10,8,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173768 : Forces 13 101 12 [1,5,11,2,0,10,8,9,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262038 : Forces 13 101 13 [1,5,0,2,11,10,8,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262039 : Forces 13 101 13 [1,5,12,2,11,10,8,9,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step262040 : Forces 13 101 13 [1,5,0,2,11,10,8,9,12,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step405905 : Forces 13 101 15 [1,5,0,2,11,10,8,9,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405906 : Forces 13 101 15 [1,5,14,2,11,10,8,9,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step405907 : Forces 13 101 15 [1,5,0,2,11,10,8,9,14,12,3,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step353026 : Forces 13 101 14 [1,5,0,2,11,10,8,9,0,12,3,4] [] Required := by
  refine splitGap ?_ step405905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262041 : Forces 13 101 13 [1,5,0,2,11,10,8,9,0,12,3,4] [] Required := by
  refine advance 3 5 ?_ step353026
  decide +kernel

theorem step173769 : Forces 13 101 12 [1,5,0,2,11,10,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step262038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262040⟩, step262041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262042 : Forces 13 101 13 [1,5,0,2,0,10,8,9,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262043 : Forces 13 101 13 [1,5,12,2,0,10,8,9,11,0,3,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step262044 : Forces 13 101 13 [1,5,0,2,12,10,8,9,11,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step353027 : Forces 13 101 14 [1,5,0,2,0,10,8,9,11,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353028 : Forces 13 101 14 [1,5,13,2,0,10,8,9,11,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353029 : Forces 13 101 14 [1,5,0,2,13,10,8,9,11,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step262045 : Forces 13 101 13 [1,5,0,2,0,10,8,9,11,12,3,4] [] Required := by
  refine splitGap ?_ step353027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353028⟩, True.intro⟩, step353029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173770 : Forces 13 101 12 [1,5,0,2,0,10,8,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step262042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262043⟩, True.intro⟩, step262044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173771 : Forces 13 101 12 [1,5,0,2,0,10,8,9,0,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step107521 : Forces 13 101 11 [1,5,0,2,0,10,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step173767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173768⟩, True.intro⟩, step173769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173770⟩, step173771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173772 : Forces 13 101 12 [1,5,0,2,0,0,8,9,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173773 : Forces 13 101 12 [1,5,11,2,0,0,8,9,10,0,3,4] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step173774 : Forces 13 101 12 [1,5,0,2,11,0,8,9,10,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step173775 : Forces 13 101 12 [1,5,0,2,0,11,8,9,10,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step173776 : Forces 13 101 12 [1,5,0,2,0,0,8,9,10,11,3,4] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step107522 : Forces 13 101 11 [1,5,0,2,0,0,8,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step173772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173773⟩, True.intro⟩, step173774⟩, step173775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107523 : Forces 13 101 11 [1,5,0,2,0,0,8,9,0,10,3,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step55714 : Forces 13 101 10 [1,5,0,2,0,0,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step107518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107519⟩, True.intro⟩, step107520⟩, step107521⟩, True.intro⟩, True.intro⟩, step107522⟩, step107523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107524 : Forces 13 101 11 [1,5,0,2,0,0,8,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107525 : Forces 13 101 11 [1,5,10,2,0,0,8,0,9,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step173777 : Forces 13 101 12 [1,5,0,2,10,0,8,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173778 : Forces 13 101 12 [1,5,11,2,10,0,8,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step353030 : Forces 13 101 14 [1,5,0,2,10,11,8,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353031 : Forces 13 101 14 [1,5,13,2,10,11,8,0,9,0,3,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step353032 : Forces 13 101 14 [1,5,0,2,10,11,8,13,9,0,3,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step353033 : Forces 13 101 14 [1,5,0,2,10,11,8,0,9,13,3,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step262046 : Forces 13 101 13 [1,5,0,2,10,11,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step353030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353032⟩, True.intro⟩, step353033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173779 : Forces 13 101 12 [1,5,0,2,10,11,8,0,9,0,3,4] [] Required := by
  refine advance 3 5 ?_ step262046
  decide +kernel

theorem step173780 : Forces 13 101 12 [1,5,0,2,10,0,8,11,9,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step173781 : Forces 13 101 12 [1,5,0,2,10,0,8,0,9,11,3,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step107526 : Forces 13 101 11 [1,5,0,2,10,0,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step173777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173778⟩, True.intro⟩, True.intro⟩, step173779⟩, True.intro⟩, step173780⟩, True.intro⟩, step173781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173782 : Forces 13 101 12 [1,5,0,2,0,10,8,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173783 : Forces 13 101 12 [1,5,11,2,0,10,8,0,9,0,3,4] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step262047 : Forces 13 101 13 [1,5,0,2,11,10,8,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262048 : Forces 13 101 13 [1,5,12,2,11,10,8,0,9,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step262049 : Forces 13 101 13 [1,5,0,2,11,10,8,12,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262050 : Forces 13 101 13 [1,5,0,2,11,10,8,0,9,12,3,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step173784 : Forces 13 101 12 [1,5,0,2,11,10,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step262047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262049⟩, True.intro⟩, step262050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262051 : Forces 13 101 13 [1,5,0,2,0,10,8,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262052 : Forces 13 101 13 [1,5,12,2,0,10,8,11,9,0,3,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step353034 : Forces 13 101 14 [1,5,0,2,12,10,8,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353035 : Forces 13 101 14 [1,5,13,2,12,10,8,11,9,0,3,4] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step353036 : Forces 13 101 14 [1,5,0,2,12,10,8,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262053 : Forces 13 101 13 [1,5,0,2,12,10,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step353034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262054 : Forces 13 101 13 [1,5,0,2,0,10,8,11,9,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173785 : Forces 13 101 12 [1,5,0,2,0,10,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step262051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262052⟩, True.intro⟩, step262053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173786 : Forces 13 101 12 [1,5,0,2,0,10,8,0,9,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step107527 : Forces 13 101 11 [1,5,0,2,0,10,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step173782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173783⟩, True.intro⟩, step173784⟩, True.intro⟩, True.intro⟩, step173785⟩, True.intro⟩, step173786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173787 : Forces 13 101 12 [1,5,0,2,0,0,8,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173788 : Forces 13 101 12 [1,5,11,2,0,0,8,10,9,0,3,4] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step262055 : Forces 13 101 13 [1,5,0,2,11,0,8,10,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step262056 : Forces 13 101 13 [1,5,12,2,11,0,8,10,9,0,3,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step262057 : Forces 13 101 13 [1,5,0,2,11,12,8,10,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262058 : Forces 13 101 13 [1,5,0,2,11,0,8,10,9,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step173789 : Forces 13 101 12 [1,5,0,2,11,0,8,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step262055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262056⟩, True.intro⟩, True.intro⟩, step262057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173790 : Forces 13 101 12 [1,5,0,2,0,11,8,10,9,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step173791 : Forces 13 101 12 [1,5,0,2,0,0,8,10,9,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step107528 : Forces 13 101 11 [1,5,0,2,0,0,8,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step173787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173788⟩, True.intro⟩, step173789⟩, step173790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107529 : Forces 13 101 11 [1,5,0,2,0,0,8,0,9,10,3,4] [] Required := by
  refine priced 7 [(1,p 0x5c941c89e39482c418820c2)] ?_
  decide +kernel

theorem step55715 : Forces 13 101 10 [1,5,0,2,0,0,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step107524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107525⟩, True.intro⟩, step107526⟩, step107527⟩, True.intro⟩, step107528⟩, True.intro⟩, step107529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107530 : Forces 13 101 11 [1,5,0,2,0,0,8,0,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107531 : Forces 13 101 11 [1,5,10,2,0,0,8,0,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step107532 : Forces 13 101 11 [1,5,0,2,10,0,8,0,0,9,3,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step173792 : Forces 13 101 12 [1,5,0,2,0,10,8,0,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step173793 : Forces 13 101 12 [1,5,11,2,0,10,8,0,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step173794 : Forces 13 101 12 [1,5,0,2,11,10,8,0,0,9,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x1954841c420c2c518828c2),(3333,p 0x264210),(1112,p 0x4210)] ?_
  decide +kernel

theorem step353037 : Forces 13 101 14 [1,5,0,2,0,10,8,11,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353038 : Forces 13 101 14 [1,5,13,2,0,10,8,11,0,9,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step405908 : Forces 13 101 15 [1,5,0,2,13,10,8,11,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405909 : Forces 13 101 15 [1,5,14,2,13,10,8,11,0,9,3,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step405910 : Forces 13 101 15 [1,5,0,2,13,10,8,11,14,9,3,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step353039 : Forces 13 101 14 [1,5,0,2,13,10,8,11,0,9,3,4] [] Required := by
  refine splitGap ?_ step405908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353040 : Forces 13 101 14 [1,5,0,2,0,10,8,11,13,9,3,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step262059 : Forces 13 101 13 [1,5,0,2,0,10,8,11,0,9,3,4] [] Required := by
  refine splitGap ?_ step353037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353038⟩, True.intro⟩, step353039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173795 : Forces 13 101 12 [1,5,0,2,0,10,8,11,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step262059
  decide +kernel

theorem step173796 : Forces 13 101 12 [1,5,0,2,0,10,8,0,11,9,3,4] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step107533 : Forces 13 101 11 [1,5,0,2,0,10,8,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step173792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173793⟩, True.intro⟩, step173794⟩, True.intro⟩, True.intro⟩, step173795⟩, step173796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173797 : Forces 13 101 12 [1,5,0,2,0,0,8,10,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step173798 : Forces 13 101 12 [1,5,11,2,0,0,8,10,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step173799 : Forces 13 101 12 [1,5,0,2,11,0,8,10,0,9,3,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a04a4e44731439882c518828c2),(1,p 0x94a4318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step353041 : Forces 13 101 14 [1,5,0,2,0,11,8,10,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353042 : Forces 13 101 14 [1,5,13,2,0,11,8,10,0,9,3,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step405911 : Forces 13 101 15 [1,5,0,2,13,11,8,10,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405912 : Forces 13 101 15 [1,5,14,2,13,11,8,10,0,9,3,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step405913 : Forces 13 101 15 [1,5,0,2,13,11,8,10,14,9,3,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step353043 : Forces 13 101 14 [1,5,0,2,13,11,8,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step405911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353044 : Forces 13 101 14 [1,5,0,2,0,11,8,10,13,9,3,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step262060 : Forces 13 101 13 [1,5,0,2,0,11,8,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step353041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353042⟩, True.intro⟩, step353043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173800 : Forces 13 101 12 [1,5,0,2,0,11,8,10,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step262060
  decide +kernel

theorem step173801 : Forces 13 101 12 [1,5,0,2,0,0,8,10,11,9,3,4] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step107534 : Forces 13 101 11 [1,5,0,2,0,0,8,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step173797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173798⟩, True.intro⟩, step173799⟩, step173800⟩, True.intro⟩, True.intro⟩, step173801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107535 : Forces 13 101 11 [1,5,0,2,0,0,8,0,10,9,3,4] [] Required := by
  refine priced 7 [(1,p 0x5c941c89e39482c418820c2)] ?_
  decide +kernel

theorem step55716 : Forces 13 101 10 [1,5,0,2,0,0,8,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step107530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107531⟩, True.intro⟩, step107532⟩, step107533⟩, True.intro⟩, step107534⟩, step107535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25168 : Forces 13 101 9 [1,5,0,2,0,0,8,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step55710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55711⟩, True.intro⟩, step55712⟩, step55713⟩, True.intro⟩, step55714⟩, step55715⟩, step55716⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
