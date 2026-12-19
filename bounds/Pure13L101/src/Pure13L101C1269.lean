import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37691 : Forces 13 101 9 [1,4,0,6,0,7,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step37692 : Forces 13 101 9 [1,4,8,6,0,7,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x659655290712831120a40e51872883942),(530,p 0xcb2ca64a0e25061e3148),(455,p 0xcb2ca64a0e21061e3148),(530,p 0xcb2aa64a0e21061e3148),(379,p 0x6594d321071a2948)] ?_
  decide +kernel

theorem step37693 : Forces 13 101 9 [1,4,0,6,8,7,3,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128308414420834518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0x32aa64210)] ?_
  decide +kernel

theorem step37694 : Forces 13 101 9 [1,4,0,6,0,7,3,8,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(417,p 0x65954a4a04a4e25261e314824418820c2),(417,p 0x32caa4a5025271e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step37695 : Forces 13 101 9 [1,4,0,6,0,7,3,0,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step79274 : Forces 13 101 10 [1,4,0,6,0,7,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step79275 : Forces 13 101 10 [1,4,9,6,0,7,3,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step79276 : Forces 13 101 10 [1,4,0,6,9,7,3,0,0,8,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d465931071483094144a083c718838c2),(1,p 0x19316a329928388418420a2c418820c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step216945 : Forces 13 101 12 [1,4,0,6,0,7,3,9,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step216946 : Forces 13 101 12 [1,4,11,6,0,7,3,9,0,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e3148),(833,p 0x3262d454a4a0314a)] ?_
  decide +kernel

theorem step216947 : Forces 13 101 12 [1,4,0,6,11,7,3,9,0,8,0,2] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step216948 : Forces 13 101 12 [1,4,0,6,0,7,3,9,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step216949 : Forces 13 101 12 [1,4,0,6,0,7,3,9,0,8,11,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step139669 : Forces 13 101 11 [1,4,0,6,0,7,3,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step216945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216946⟩, True.intro⟩, step216947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216948⟩, True.intro⟩, step216949⟩, True.intro⟩
  decide +kernel

theorem step79277 : Forces 13 101 10 [1,4,0,6,0,7,3,9,0,8,0,2] [] Required := by
  refine advance 5 7 ?_ step139669
  decide +kernel

theorem step79278 : Forces 13 101 10 [1,4,0,6,0,7,3,0,9,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step309867 : Forces 13 101 13 [1,4,0,6,0,7,3,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step309868 : Forces 13 101 13 [1,4,12,6,0,7,3,0,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309869 : Forces 13 101 13 [1,4,0,6,12,7,3,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step381540 : Forces 13 101 14 [1,4,0,6,0,7,3,12,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381541 : Forces 13 101 14 [1,4,13,6,0,7,3,12,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381542 : Forces 13 101 14 [1,4,0,6,13,7,3,12,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381543 : Forces 13 101 14 [1,4,0,6,0,7,3,12,13,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step309870 : Forces 13 101 13 [1,4,0,6,0,7,3,12,0,8,9,2] [] Required := by
  refine splitGap ?_ step381540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381541⟩, True.intro⟩, step381542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381544 : Forces 13 101 14 [1,4,0,6,0,7,3,0,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381545 : Forces 13 101 14 [1,4,13,6,0,7,3,0,12,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381546 : Forces 13 101 14 [1,4,0,6,13,7,3,0,12,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381547 : Forces 13 101 14 [1,4,0,6,0,7,3,13,12,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step309871 : Forces 13 101 13 [1,4,0,6,0,7,3,0,12,8,9,2] [] Required := by
  refine splitGap ?_ step381544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381545⟩, True.intro⟩, step381546⟩, True.intro⟩, True.intro⟩, step381547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216950 : Forces 13 101 12 [1,4,0,6,0,7,3,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step309867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309868⟩, True.intro⟩, step309869⟩, True.intro⟩, True.intro⟩, step309870⟩, step309871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139670 : Forces 13 101 11 [1,4,0,6,0,7,3,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step216950
  decide +kernel

theorem step79279 : Forces 13 101 10 [1,4,0,6,0,7,3,0,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step139670
  decide +kernel

theorem step37696 : Forces 13 101 9 [1,4,0,6,0,7,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step79274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79275⟩, True.intro⟩, step79276⟩, True.intro⟩, True.intro⟩, step79277⟩, step79278⟩, True.intro⟩, step79279⟩, True.intro⟩
  decide +kernel

theorem step37697 : Forces 13 101 9 [1,4,0,6,0,7,3,0,0,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16917 : Forces 13 101 8 [1,4,0,6,0,7,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37692⟩, True.intro⟩, step37693⟩, True.intro⟩, True.intro⟩, step37694⟩, step37695⟩, step37696⟩, step37697⟩, True.intro⟩
  decide +kernel

theorem step37698 : Forces 13 101 9 [1,4,0,6,0,0,3,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step37699 : Forces 13 101 9 [1,4,8,6,0,0,3,7,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step37700 : Forces 13 101 9 [1,4,0,6,8,0,3,7,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964b4a0524e4c831441882c518828c2),(527,p 0x65964a4a0524e44831441882c518828c2),(526,p 0x195494a418c6),(526,p 0x325294)] ?_
  decide +kernel

theorem step37701 : Forces 13 101 9 [1,4,0,6,0,8,3,7,0,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x65964a4a0524e25262239482c418820c2),(263,p 0x65954a4a04a4e252622394824418820c2),(790,p 0x32caa4a5025271e314824418820c2),(526,p 0xcaa4a52),(790,p 0x325294)] ?_
  decide +kernel

theorem step79280 : Forces 13 101 10 [1,4,0,6,0,0,3,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step79281 : Forces 13 101 10 [1,4,9,6,0,0,3,7,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step79282 : Forces 13 101 10 [1,4,0,6,9,0,3,7,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step79283 : Forces 13 101 10 [1,4,0,6,0,9,3,7,8,0,0,2] [] Required := by
  refine priced 9998 [(226,p 0x32c98a48c520628e314626494844718838c2),(38,p 0x32c98a48c520628e29462641482c418820c2),(1019,p 0x65931491e314824418820c2),(396,p 0x62d6)] ?_
  decide +kernel

theorem step79284 : Forces 13 101 10 [1,4,0,6,0,0,3,7,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step309872 : Forces 13 101 13 [1,4,0,6,0,0,3,7,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step309873 : Forces 13 101 13 [1,4,12,6,0,0,3,7,8,0,9,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step309874 : Forces 13 101 13 [1,4,0,6,12,0,3,7,8,0,9,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step309875 : Forces 13 101 13 [1,4,0,6,0,12,3,7,8,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309876 : Forces 13 101 13 [1,4,0,6,0,0,3,7,8,12,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step216951 : Forces 13 101 12 [1,4,0,6,0,0,3,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step309872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309873⟩, True.intro⟩, step309874⟩, step309875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139671 : Forces 13 101 11 [1,4,0,6,0,0,3,7,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step216951
  decide +kernel

theorem step79285 : Forces 13 101 10 [1,4,0,6,0,0,3,7,8,0,9,2] [] Required := by
  refine advance 6 8 ?_ step139671
  decide +kernel

theorem step37702 : Forces 13 101 9 [1,4,0,6,0,0,3,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step79280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79281⟩, True.intro⟩, step79282⟩, step79283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79284⟩, step79285⟩, True.intro⟩
  decide +kernel

theorem step79286 : Forces 13 101 10 [1,4,0,6,0,0,3,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79287 : Forces 13 101 10 [1,4,9,6,0,0,3,7,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step79288 : Forces 13 101 10 [1,4,0,6,9,0,3,7,0,8,0,2] [] Required := by
  refine priced 9999 [(111,p 0x3262d464c4a0624e54931441882c518828c2),(333,p 0x3262d464a4a0524e4c831441882c518828c2),(667,p 0x3262d464a4a0524e44831439882c518828c2),(2889,p 0x5ad6)] ?_
  decide +kernel

theorem step216952 : Forces 13 101 12 [1,4,0,6,0,9,3,7,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step216953 : Forces 13 101 12 [1,4,11,6,0,9,3,7,0,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e3148),(833,p 0x3262d454a4a0314a)] ?_
  decide +kernel

theorem step216954 : Forces 13 101 12 [1,4,0,6,11,9,3,7,0,8,0,2] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step216955 : Forces 13 101 12 [1,4,0,6,0,9,3,7,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step216956 : Forces 13 101 12 [1,4,0,6,0,9,3,7,0,8,11,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step139672 : Forces 13 101 11 [1,4,0,6,0,9,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step216952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216953⟩, True.intro⟩, step216954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216955⟩, True.intro⟩, step216956⟩, True.intro⟩
  decide +kernel

theorem step79289 : Forces 13 101 10 [1,4,0,6,0,9,3,7,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step139672
  decide +kernel

theorem step79290 : Forces 13 101 10 [1,4,0,6,0,0,3,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step309877 : Forces 13 101 13 [1,4,0,6,0,0,3,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step309878 : Forces 13 101 13 [1,4,12,6,0,0,3,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step381548 : Forces 13 101 14 [1,4,0,6,12,0,3,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381549 : Forces 13 101 14 [1,4,13,6,12,0,3,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step420777 : Forces 13 101 15 [1,4,0,6,12,13,3,7,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420778 : Forces 13 101 15 [1,4,14,6,12,13,3,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420779 : Forces 13 101 15 [1,4,0,6,12,13,3,7,14,8,9,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step381550 : Forces 13 101 14 [1,4,0,6,12,13,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step420777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381551 : Forces 13 101 14 [1,4,0,6,12,0,3,7,13,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step309879 : Forces 13 101 13 [1,4,0,6,12,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step381548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381549⟩, True.intro⟩, True.intro⟩, step381550⟩, True.intro⟩, True.intro⟩, step381551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381552 : Forces 13 101 14 [1,4,0,6,0,12,3,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381553 : Forces 13 101 14 [1,4,13,6,0,12,3,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381554 : Forces 13 101 14 [1,4,0,6,13,12,3,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381555 : Forces 13 101 14 [1,4,0,6,0,12,3,7,13,8,9,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step309880 : Forces 13 101 13 [1,4,0,6,0,12,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step381552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381553⟩, True.intro⟩, step381554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309881 : Forces 13 101 13 [1,4,0,6,0,0,3,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step216957 : Forces 13 101 12 [1,4,0,6,0,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step309877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309878⟩, True.intro⟩, step309879⟩, step309880⟩, True.intro⟩, True.intro⟩, step309881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139673 : Forces 13 101 11 [1,4,0,6,0,0,3,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step216957
  decide +kernel

theorem step79291 : Forces 13 101 10 [1,4,0,6,0,0,3,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step139673
  decide +kernel

theorem step37703 : Forces 13 101 9 [1,4,0,6,0,0,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step79286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79287⟩, True.intro⟩, step79288⟩, step79289⟩, True.intro⟩, True.intro⟩, step79290⟩, True.intro⟩, step79291⟩, True.intro⟩
  decide +kernel

theorem step37704 : Forces 13 101 9 [1,4,0,6,0,0,3,7,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16918 : Forces 13 101 8 [1,4,0,6,0,0,3,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step37698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37699⟩, True.intro⟩, step37700⟩, step37701⟩, True.intro⟩, True.intro⟩, step37702⟩, step37703⟩, step37704⟩, True.intro⟩
  decide +kernel

theorem step37705 : Forces 13 101 9 [1,4,0,6,0,0,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step37706 : Forces 13 101 9 [1,4,8,6,0,0,3,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step79292 : Forces 13 101 10 [1,4,0,6,8,0,3,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79293 : Forces 13 101 10 [1,4,9,6,8,0,3,0,7,0,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step79294 : Forces 13 101 10 [1,4,0,6,8,9,3,0,7,0,0,2] [] Required := by
  refine priced 10004 [(50,p 0x32c98a499310718830a414520844718838c2),(148,p 0x32c98a499310718830a41452083c718838c2),(50,p 0x32c98a49529071283094144a083c718838c2),(1039,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step79295 : Forces 13 101 10 [1,4,0,6,8,0,3,9,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831439882c518828c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step79296 : Forces 13 101 10 [1,4,0,6,8,0,3,0,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step139674 : Forces 13 101 11 [1,4,0,6,8,0,3,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139675 : Forces 13 101 11 [1,4,10,6,8,0,3,0,7,0,9,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step139676 : Forces 13 101 11 [1,4,0,6,8,10,3,0,7,0,9,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a49931071483094144a083c718838c2),(454,p 0x3262924c941c420c2c418820c2),(1364,p 0x5294)] ?_
  decide +kernel

theorem step139677 : Forces 13 101 11 [1,4,0,6,8,0,3,10,7,0,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step309882 : Forces 13 101 13 [1,4,0,6,8,0,3,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309883 : Forces 13 101 13 [1,4,12,6,8,0,3,0,7,10,9,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step309884 : Forces 13 101 13 [1,4,0,6,8,12,3,0,7,10,9,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step309885 : Forces 13 101 13 [1,4,0,6,8,0,3,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step216958 : Forces 13 101 12 [1,4,0,6,8,0,3,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step309882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309883⟩, True.intro⟩, True.intro⟩, step309884⟩, True.intro⟩, step309885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139678 : Forces 13 101 11 [1,4,0,6,8,0,3,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step216958
  decide +kernel

theorem step79297 : Forces 13 101 10 [1,4,0,6,8,0,3,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step139674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139675⟩, True.intro⟩, True.intro⟩, step139676⟩, True.intro⟩, step139677⟩, True.intro⟩, step139678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37707 : Forces 13 101 9 [1,4,0,6,8,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step79292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79293⟩, True.intro⟩, True.intro⟩, step79294⟩, True.intro⟩, step79295⟩, True.intro⟩, step79296⟩, step79297⟩, True.intro⟩
  decide +kernel

theorem step37708 : Forces 13 101 9 [1,4,0,6,0,8,3,0,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step79298 : Forces 13 101 10 [1,4,0,6,0,0,3,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step79299 : Forces 13 101 10 [1,4,9,6,0,0,3,8,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step79300 : Forces 13 101 10 [1,4,0,6,9,0,3,8,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step79301 : Forces 13 101 10 [1,4,0,6,0,9,3,8,7,0,0,2] [] Required := by
  refine priced 9998 [(226,p 0x32c98a48c520628e314626494844718838c2),(38,p 0x32c98a48c520628e29462641482c418820c2),(1019,p 0x65931491e314824418820c2),(396,p 0x62d6)] ?_
  decide +kernel

theorem step79302 : Forces 13 101 10 [1,4,0,6,0,0,3,8,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step79303 : Forces 13 101 10 [1,4,0,6,0,0,3,8,7,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step37709 : Forces 13 101 9 [1,4,0,6,0,0,3,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step79298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79299⟩, True.intro⟩, step79300⟩, step79301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79302⟩, step79303⟩, True.intro⟩
  decide +kernel

theorem step37710 : Forces 13 101 9 [1,4,0,6,0,0,3,0,7,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79304 : Forces 13 101 10 [1,4,0,6,0,0,3,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79305 : Forces 13 101 10 [1,4,9,6,0,0,3,0,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step216959 : Forces 13 101 12 [1,4,0,6,9,0,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step216960 : Forces 13 101 12 [1,4,11,6,9,0,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step309886 : Forces 13 101 13 [1,4,0,6,9,11,3,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309887 : Forces 13 101 13 [1,4,12,6,9,11,3,0,7,0,8,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step309888 : Forces 13 101 13 [1,4,0,6,9,11,3,12,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step309889 : Forces 13 101 13 [1,4,0,6,9,11,3,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step216961 : Forces 13 101 12 [1,4,0,6,9,11,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step309886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309888⟩, True.intro⟩, step309889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216962 : Forces 13 101 12 [1,4,0,6,9,0,3,11,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step309890 : Forces 13 101 13 [1,4,0,6,9,0,3,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309891 : Forces 13 101 13 [1,4,12,6,9,0,3,0,7,11,8,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step309892 : Forces 13 101 13 [1,4,0,6,9,12,3,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step309893 : Forces 13 101 13 [1,4,0,6,9,0,3,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step216963 : Forces 13 101 12 [1,4,0,6,9,0,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step309890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309891⟩, True.intro⟩, True.intro⟩, step309892⟩, True.intro⟩, step309893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139679 : Forces 13 101 11 [1,4,0,6,9,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step216959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216960⟩, True.intro⟩, True.intro⟩, step216961⟩, True.intro⟩, step216962⟩, True.intro⟩, step216963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79306 : Forces 13 101 10 [1,4,0,6,9,0,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139679
  decide +kernel

theorem step216964 : Forces 13 101 12 [1,4,0,6,0,9,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step216965 : Forces 13 101 12 [1,4,11,6,0,9,3,0,7,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e2948)] ?_
  decide +kernel

theorem step381556 : Forces 13 101 14 [1,4,0,6,11,9,3,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381557 : Forces 13 101 14 [1,4,13,6,11,9,3,0,7,0,8,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step381558 : Forces 13 101 14 [1,4,0,6,11,9,3,13,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step381559 : Forces 13 101 14 [1,4,0,6,11,9,3,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step309894 : Forces 13 101 13 [1,4,0,6,11,9,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step381556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381558⟩, True.intro⟩, step381559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216966 : Forces 13 101 12 [1,4,0,6,11,9,3,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step309894
  decide +kernel

theorem step381560 : Forces 13 101 14 [1,4,0,6,0,9,3,11,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381561 : Forces 13 101 14 [1,4,13,6,0,9,3,11,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step381562 : Forces 13 101 14 [1,4,0,6,13,9,3,11,7,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step381563 : Forces 13 101 14 [1,4,0,6,0,9,3,11,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step309895 : Forces 13 101 13 [1,4,0,6,0,9,3,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step381560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381561⟩, True.intro⟩, step381562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216967 : Forces 13 101 12 [1,4,0,6,0,9,3,11,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step309895
  decide +kernel

theorem step381564 : Forces 13 101 14 [1,4,0,6,0,9,3,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381565 : Forces 13 101 14 [1,4,13,6,0,9,3,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step381566 : Forces 13 101 14 [1,4,0,6,13,9,3,0,7,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step381567 : Forces 13 101 14 [1,4,0,6,0,9,3,13,7,11,8,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step309896 : Forces 13 101 13 [1,4,0,6,0,9,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step381564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381565⟩, True.intro⟩, step381566⟩, True.intro⟩, True.intro⟩, step381567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216968 : Forces 13 101 12 [1,4,0,6,0,9,3,0,7,11,8,2] [] Required := by
  refine advance 5 7 ?_ step309896
  decide +kernel

theorem step139680 : Forces 13 101 11 [1,4,0,6,0,9,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step216964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216965⟩, True.intro⟩, step216966⟩, True.intro⟩, True.intro⟩, step216967⟩, True.intro⟩, step216968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79307 : Forces 13 101 10 [1,4,0,6,0,9,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139680
  decide +kernel

theorem step216969 : Forces 13 101 12 [1,4,0,6,0,0,3,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step216970 : Forces 13 101 12 [1,4,11,6,0,0,3,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step216971 : Forces 13 101 12 [1,4,0,6,11,0,3,9,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step381568 : Forces 13 101 14 [1,4,0,6,0,11,3,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381569 : Forces 13 101 14 [1,4,13,6,0,11,3,9,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step381570 : Forces 13 101 14 [1,4,0,6,13,11,3,9,7,0,8,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step381571 : Forces 13 101 14 [1,4,0,6,0,11,3,9,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step309897 : Forces 13 101 13 [1,4,0,6,0,11,3,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step381568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381569⟩, True.intro⟩, step381570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216972 : Forces 13 101 12 [1,4,0,6,0,11,3,9,7,0,8,2] [] Required := by
  refine advance 6 8 ?_ step309897
  decide +kernel

theorem step216973 : Forces 13 101 12 [1,4,0,6,0,0,3,9,7,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step139681 : Forces 13 101 11 [1,4,0,6,0,0,3,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step216969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216970⟩, True.intro⟩, step216971⟩, step216972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79308 : Forces 13 101 10 [1,4,0,6,0,0,3,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139681
  decide +kernel

theorem step216974 : Forces 13 101 12 [1,4,0,6,0,0,3,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step216975 : Forces 13 101 12 [1,4,11,6,0,0,3,0,7,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step216976 : Forces 13 101 12 [1,4,0,6,11,0,3,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step309898 : Forces 13 101 13 [1,4,0,6,0,11,3,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step309899 : Forces 13 101 13 [1,4,12,6,0,11,3,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309900 : Forces 13 101 13 [1,4,0,6,12,11,3,0,7,9,8,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step309901 : Forces 13 101 13 [1,4,0,6,0,11,3,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step216977 : Forces 13 101 12 [1,4,0,6,0,11,3,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step309898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309899⟩, True.intro⟩, step309900⟩, True.intro⟩, True.intro⟩, step309901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216978 : Forces 13 101 12 [1,4,0,6,0,0,3,11,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step139682 : Forces 13 101 11 [1,4,0,6,0,0,3,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step216974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216975⟩, True.intro⟩, step216976⟩, step216977⟩, True.intro⟩, step216978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79309 : Forces 13 101 10 [1,4,0,6,0,0,3,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step139682
  decide +kernel

theorem step37711 : Forces 13 101 9 [1,4,0,6,0,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step79304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79305⟩, True.intro⟩, step79306⟩, step79307⟩, True.intro⟩, step79308⟩, True.intro⟩, step79309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16919 : Forces 13 101 8 [1,4,0,6,0,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step37705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37706⟩, True.intro⟩, step37707⟩, step37708⟩, True.intro⟩, step37709⟩, True.intro⟩, step37710⟩, step37711⟩, True.intro⟩
  decide +kernel

end Pure13L101
