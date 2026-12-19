import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44857 : Forces 13 101 9 [2,1,0,7,0,0,5,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44858 : Forces 13 101 9 [2,1,8,7,0,0,5,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step92423 : Forces 13 101 10 [2,1,0,7,8,0,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92424 : Forces 13 101 10 [2,1,9,7,8,0,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237392 : Forces 13 101 12 [2,1,0,7,8,9,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step237393 : Forces 13 101 12 [2,1,11,7,8,9,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step237394 : Forces 13 101 12 [2,1,0,7,8,9,5,11,0,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x659312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step237395 : Forces 13 101 12 [2,1,0,7,8,9,5,0,11,0,6,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step237396 : Forces 13 101 12 [2,1,0,7,8,9,5,0,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step155655 : Forces 13 101 11 [2,1,0,7,8,9,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step237392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237394⟩, step237395⟩, step237396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92425 : Forces 13 101 10 [2,1,0,7,8,9,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155655
  decide +kernel

theorem step92426 : Forces 13 101 10 [2,1,0,7,8,0,5,9,0,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step237397 : Forces 13 101 12 [2,1,0,7,8,0,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237398 : Forces 13 101 12 [2,1,11,7,8,0,5,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step332872 : Forces 13 101 13 [2,1,0,7,8,11,5,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332873 : Forces 13 101 13 [2,1,12,7,8,11,5,0,9,0,6,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step332874 : Forces 13 101 13 [2,1,0,7,8,11,5,12,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332875 : Forces 13 101 13 [2,1,0,7,8,11,5,0,9,12,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step237399 : Forces 13 101 12 [2,1,0,7,8,11,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step332872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332874⟩, True.intro⟩, step332875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237400 : Forces 13 101 12 [2,1,0,7,8,0,5,11,9,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332876 : Forces 13 101 13 [2,1,0,7,8,0,5,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332877 : Forces 13 101 13 [2,1,12,7,8,0,5,0,9,11,6,4] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step332878 : Forces 13 101 13 [2,1,0,7,8,12,5,0,9,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step332879 : Forces 13 101 13 [2,1,0,7,8,0,5,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step237401 : Forces 13 101 12 [2,1,0,7,8,0,5,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step332876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332877⟩, True.intro⟩, True.intro⟩, step332878⟩, True.intro⟩, step332879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155656 : Forces 13 101 11 [2,1,0,7,8,0,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237398⟩, True.intro⟩, True.intro⟩, step237399⟩, True.intro⟩, step237400⟩, True.intro⟩, step237401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92427 : Forces 13 101 10 [2,1,0,7,8,0,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155656
  decide +kernel

theorem step92428 : Forces 13 101 10 [2,1,0,7,8,0,5,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step44859 : Forces 13 101 9 [2,1,0,7,8,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92424⟩, True.intro⟩, True.intro⟩, step92425⟩, True.intro⟩, step92426⟩, step92427⟩, step92428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92429 : Forces 13 101 10 [2,1,0,7,0,8,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step92430 : Forces 13 101 10 [2,1,9,7,0,8,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237402 : Forces 13 101 12 [2,1,0,7,9,8,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step237403 : Forces 13 101 12 [2,1,11,7,9,8,5,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step237404 : Forces 13 101 12 [2,1,0,7,9,8,5,11,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237405 : Forces 13 101 12 [2,1,0,7,9,8,5,0,11,0,6,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step237406 : Forces 13 101 12 [2,1,0,7,9,8,5,0,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step155657 : Forces 13 101 11 [2,1,0,7,9,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step237402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237404⟩, step237405⟩, step237406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92431 : Forces 13 101 10 [2,1,0,7,9,8,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155657
  decide +kernel

theorem step237407 : Forces 13 101 12 [2,1,0,7,0,8,5,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237408 : Forces 13 101 12 [2,1,11,7,0,8,5,9,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step332880 : Forces 13 101 13 [2,1,0,7,11,8,5,9,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332881 : Forces 13 101 13 [2,1,12,7,11,8,5,9,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step332882 : Forces 13 101 13 [2,1,0,7,11,8,5,9,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332883 : Forces 13 101 13 [2,1,0,7,11,8,5,9,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237409 : Forces 13 101 12 [2,1,0,7,11,8,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step332880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332882⟩, step332883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332884 : Forces 13 101 13 [2,1,0,7,0,8,5,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332885 : Forces 13 101 13 [2,1,12,7,0,8,5,9,11,0,6,4] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step332886 : Forces 13 101 13 [2,1,0,7,12,8,5,9,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step332887 : Forces 13 101 13 [2,1,0,7,0,8,5,9,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237410 : Forces 13 101 12 [2,1,0,7,0,8,5,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step332884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332885⟩, True.intro⟩, step332886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332888 : Forces 13 101 13 [2,1,0,7,0,8,5,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332889 : Forces 13 101 13 [2,1,12,7,0,8,5,9,0,11,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step443228 : Forces 13 101 16 [2,1,0,7,12,8,5,9,0,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443229 : Forces 13 101 16 [2,1,15,7,12,8,5,9,0,11,6,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step443230 : Forces 13 101 16 [2,1,0,7,12,8,5,9,15,11,6,4] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step429023 : Forces 13 101 15 [2,1,0,7,12,8,5,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step443228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395840 : Forces 13 101 14 [2,1,0,7,12,8,5,9,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step429023
  decide +kernel

theorem step332890 : Forces 13 101 13 [2,1,0,7,12,8,5,9,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step395840
  decide +kernel

theorem step332891 : Forces 13 101 13 [2,1,0,7,0,8,5,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step237411 : Forces 13 101 12 [2,1,0,7,0,8,5,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step332888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332889⟩, True.intro⟩, step332890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155658 : Forces 13 101 11 [2,1,0,7,0,8,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step237407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237408⟩, True.intro⟩, step237409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237410⟩, step237411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92432 : Forces 13 101 10 [2,1,0,7,0,8,5,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155658
  decide +kernel

theorem step237412 : Forces 13 101 12 [2,1,0,7,0,8,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237413 : Forces 13 101 12 [2,1,11,7,0,8,5,0,9,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step237414 : Forces 13 101 12 [2,1,0,7,11,8,5,0,9,0,6,4] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step332892 : Forces 13 101 13 [2,1,0,7,0,8,5,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332893 : Forces 13 101 13 [2,1,12,7,0,8,5,11,9,0,6,4] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step332894 : Forces 13 101 13 [2,1,0,7,12,8,5,11,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step332895 : Forces 13 101 13 [2,1,0,7,0,8,5,11,9,12,6,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237415 : Forces 13 101 12 [2,1,0,7,0,8,5,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step332892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332893⟩, True.intro⟩, step332894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237416 : Forces 13 101 12 [2,1,0,7,0,8,5,0,9,11,6,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155659 : Forces 13 101 11 [2,1,0,7,0,8,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237413⟩, True.intro⟩, step237414⟩, True.intro⟩, True.intro⟩, step237415⟩, True.intro⟩, step237416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92433 : Forces 13 101 10 [2,1,0,7,0,8,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155659
  decide +kernel

theorem step237417 : Forces 13 101 12 [2,1,0,7,0,8,5,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237418 : Forces 13 101 12 [2,1,11,7,0,8,5,0,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step237419 : Forces 13 101 12 [2,1,0,7,11,8,5,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step332896 : Forces 13 101 13 [2,1,0,7,0,8,5,11,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332897 : Forces 13 101 13 [2,1,12,7,0,8,5,11,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step332898 : Forces 13 101 13 [2,1,0,7,12,8,5,11,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332899 : Forces 13 101 13 [2,1,0,7,0,8,5,11,12,9,6,4] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237420 : Forces 13 101 12 [2,1,0,7,0,8,5,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step332896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332897⟩, True.intro⟩, step332898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237421 : Forces 13 101 12 [2,1,0,7,0,8,5,0,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155660 : Forces 13 101 11 [2,1,0,7,0,8,5,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step237417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237418⟩, True.intro⟩, step237419⟩, True.intro⟩, True.intro⟩, step237420⟩, step237421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92434 : Forces 13 101 10 [2,1,0,7,0,8,5,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155660
  decide +kernel

theorem step44860 : Forces 13 101 9 [2,1,0,7,0,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92430⟩, True.intro⟩, step92431⟩, True.intro⟩, True.intro⟩, step92432⟩, step92433⟩, step92434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92435 : Forces 13 101 10 [2,1,0,7,0,0,5,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92436 : Forces 13 101 10 [2,1,9,7,0,0,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237422 : Forces 13 101 12 [2,1,0,7,9,0,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237423 : Forces 13 101 12 [2,1,11,7,9,0,5,8,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step237424 : Forces 13 101 12 [2,1,0,7,9,11,5,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step237425 : Forces 13 101 12 [2,1,0,7,9,0,5,8,11,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332900 : Forces 13 101 13 [2,1,0,7,9,0,5,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332901 : Forces 13 101 13 [2,1,12,7,9,0,5,8,0,11,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step332902 : Forces 13 101 13 [2,1,0,7,9,12,5,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step332903 : Forces 13 101 13 [2,1,0,7,9,0,5,8,12,11,6,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step237426 : Forces 13 101 12 [2,1,0,7,9,0,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step332900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332901⟩, True.intro⟩, True.intro⟩, step332902⟩, True.intro⟩, True.intro⟩, step332903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155661 : Forces 13 101 11 [2,1,0,7,9,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step237422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237423⟩, True.intro⟩, True.intro⟩, step237424⟩, True.intro⟩, True.intro⟩, step237425⟩, step237426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92437 : Forces 13 101 10 [2,1,0,7,9,0,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155661
  decide +kernel

theorem step237427 : Forces 13 101 12 [2,1,0,7,0,9,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237428 : Forces 13 101 12 [2,1,11,7,0,9,5,8,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step332904 : Forces 13 101 13 [2,1,0,7,11,9,5,8,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332905 : Forces 13 101 13 [2,1,12,7,11,9,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step332906 : Forces 13 101 13 [2,1,0,7,11,9,5,8,12,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step332907 : Forces 13 101 13 [2,1,0,7,11,9,5,8,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237429 : Forces 13 101 12 [2,1,0,7,11,9,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step332904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332906⟩, step332907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332908 : Forces 13 101 13 [2,1,0,7,0,9,5,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332909 : Forces 13 101 13 [2,1,12,7,0,9,5,8,11,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step332910 : Forces 13 101 13 [2,1,0,7,12,9,5,8,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step332911 : Forces 13 101 13 [2,1,0,7,0,9,5,8,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237430 : Forces 13 101 12 [2,1,0,7,0,9,5,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step332908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332909⟩, True.intro⟩, step332910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332912 : Forces 13 101 13 [2,1,0,7,0,9,5,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332913 : Forces 13 101 13 [2,1,12,7,0,9,5,8,0,11,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step332914 : Forces 13 101 13 [2,1,0,7,12,9,5,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step332915 : Forces 13 101 13 [2,1,0,7,0,9,5,8,12,11,6,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237431 : Forces 13 101 12 [2,1,0,7,0,9,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step332912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332913⟩, True.intro⟩, step332914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155662 : Forces 13 101 11 [2,1,0,7,0,9,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step237427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237428⟩, True.intro⟩, step237429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237430⟩, step237431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92438 : Forces 13 101 10 [2,1,0,7,0,9,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155662
  decide +kernel

theorem step237432 : Forces 13 101 12 [2,1,0,7,0,0,5,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step237433 : Forces 13 101 12 [2,1,11,7,0,0,5,8,9,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a4913c52902946),(1,p 0xc94a4913c52902946)] ?_
  decide +kernel

theorem step237434 : Forces 13 101 12 [2,1,0,7,11,0,5,8,9,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332916 : Forces 13 101 13 [2,1,0,7,0,11,5,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332917 : Forces 13 101 13 [2,1,12,7,0,11,5,8,9,0,6,4] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step332918 : Forces 13 101 13 [2,1,0,7,12,11,5,8,9,0,6,4] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step332919 : Forces 13 101 13 [2,1,0,7,0,11,5,8,9,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step237435 : Forces 13 101 12 [2,1,0,7,0,11,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step332916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332917⟩, True.intro⟩, step332918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237436 : Forces 13 101 12 [2,1,0,7,0,0,5,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155663 : Forces 13 101 11 [2,1,0,7,0,0,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step237432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237433⟩, True.intro⟩, step237434⟩, step237435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92439 : Forces 13 101 10 [2,1,0,7,0,0,5,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155663
  decide +kernel

theorem step237437 : Forces 13 101 12 [2,1,0,7,0,0,5,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237438 : Forces 13 101 12 [2,1,11,7,0,0,5,8,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step332920 : Forces 13 101 13 [2,1,0,7,11,0,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332921 : Forces 13 101 13 [2,1,12,7,11,0,5,8,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step429024 : Forces 13 101 15 [2,1,0,7,11,12,5,8,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429025 : Forces 13 101 15 [2,1,14,7,11,12,5,8,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429026 : Forces 13 101 15 [2,1,0,7,11,12,5,8,14,9,6,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step395841 : Forces 13 101 14 [2,1,0,7,11,12,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step429024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332922 : Forces 13 101 13 [2,1,0,7,11,12,5,8,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step395841
  decide +kernel

theorem step332923 : Forces 13 101 13 [2,1,0,7,11,0,5,8,12,9,6,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237439 : Forces 13 101 12 [2,1,0,7,11,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step332920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332921⟩, True.intro⟩, True.intro⟩, step332922⟩, True.intro⟩, True.intro⟩, step332923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332924 : Forces 13 101 13 [2,1,0,7,0,11,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332925 : Forces 13 101 13 [2,1,12,7,0,11,5,8,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step332926 : Forces 13 101 13 [2,1,0,7,12,11,5,8,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332927 : Forces 13 101 13 [2,1,0,7,0,11,5,8,12,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237440 : Forces 13 101 12 [2,1,0,7,0,11,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step332924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332925⟩, True.intro⟩, step332926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237441 : Forces 13 101 12 [2,1,0,7,0,0,5,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step155664 : Forces 13 101 11 [2,1,0,7,0,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step237437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237438⟩, True.intro⟩, step237439⟩, step237440⟩, True.intro⟩, True.intro⟩, step237441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92440 : Forces 13 101 10 [2,1,0,7,0,0,5,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155664
  decide +kernel

theorem step44861 : Forces 13 101 9 [2,1,0,7,0,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step92435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92436⟩, True.intro⟩, step92437⟩, step92438⟩, True.intro⟩, True.intro⟩, step92439⟩, step92440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92441 : Forces 13 101 10 [2,1,0,7,0,0,5,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92442 : Forces 13 101 10 [2,1,9,7,0,0,5,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237442 : Forces 13 101 12 [2,1,0,7,9,0,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237443 : Forces 13 101 12 [2,1,11,7,9,0,5,0,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step237444 : Forces 13 101 12 [2,1,0,7,9,11,5,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step237445 : Forces 13 101 12 [2,1,0,7,9,0,5,11,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332928 : Forces 13 101 13 [2,1,0,7,9,0,5,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332929 : Forces 13 101 13 [2,1,12,7,9,0,5,0,8,11,6,4] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step332930 : Forces 13 101 13 [2,1,0,7,9,12,5,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step332931 : Forces 13 101 13 [2,1,0,7,9,0,5,12,8,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step237446 : Forces 13 101 12 [2,1,0,7,9,0,5,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step332928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332929⟩, True.intro⟩, True.intro⟩, step332930⟩, True.intro⟩, step332931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155665 : Forces 13 101 11 [2,1,0,7,9,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237443⟩, True.intro⟩, True.intro⟩, step237444⟩, True.intro⟩, step237445⟩, True.intro⟩, step237446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92443 : Forces 13 101 10 [2,1,0,7,9,0,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155665
  decide +kernel

theorem step237447 : Forces 13 101 12 [2,1,0,7,0,9,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237448 : Forces 13 101 12 [2,1,11,7,0,9,5,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step332932 : Forces 13 101 13 [2,1,0,7,11,9,5,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332933 : Forces 13 101 13 [2,1,12,7,11,9,5,0,8,0,6,4] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step332934 : Forces 13 101 13 [2,1,0,7,11,9,5,12,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step332935 : Forces 13 101 13 [2,1,0,7,11,9,5,0,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237449 : Forces 13 101 12 [2,1,0,7,11,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step332932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332934⟩, True.intro⟩, step332935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332936 : Forces 13 101 13 [2,1,0,7,0,9,5,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332937 : Forces 13 101 13 [2,1,12,7,0,9,5,11,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step332938 : Forces 13 101 13 [2,1,0,7,12,9,5,11,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step332939 : Forces 13 101 13 [2,1,0,7,0,9,5,11,8,12,6,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237450 : Forces 13 101 12 [2,1,0,7,0,9,5,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step332936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332937⟩, True.intro⟩, step332938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237451 : Forces 13 101 12 [2,1,0,7,0,9,5,0,8,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155666 : Forces 13 101 11 [2,1,0,7,0,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237448⟩, True.intro⟩, step237449⟩, True.intro⟩, True.intro⟩, step237450⟩, True.intro⟩, step237451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92444 : Forces 13 101 10 [2,1,0,7,0,9,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155666
  decide +kernel

theorem step237452 : Forces 13 101 12 [2,1,0,7,0,0,5,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step237453 : Forces 13 101 12 [2,1,11,7,0,0,5,9,8,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step237454 : Forces 13 101 12 [2,1,0,7,11,0,5,9,8,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332940 : Forces 13 101 13 [2,1,0,7,0,11,5,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332941 : Forces 13 101 13 [2,1,12,7,0,11,5,9,8,0,6,4] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step332942 : Forces 13 101 13 [2,1,0,7,12,11,5,9,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step332943 : Forces 13 101 13 [2,1,0,7,0,11,5,9,8,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step237455 : Forces 13 101 12 [2,1,0,7,0,11,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step332940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332941⟩, True.intro⟩, step332942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237456 : Forces 13 101 12 [2,1,0,7,0,0,5,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155667 : Forces 13 101 11 [2,1,0,7,0,0,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step237452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237453⟩, True.intro⟩, step237454⟩, step237455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92445 : Forces 13 101 10 [2,1,0,7,0,0,5,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155667
  decide +kernel

theorem step92446 : Forces 13 101 10 [2,1,0,7,0,0,5,0,8,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44862 : Forces 13 101 9 [2,1,0,7,0,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step92441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92442⟩, True.intro⟩, step92443⟩, step92444⟩, True.intro⟩, step92445⟩, True.intro⟩, step92446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92447 : Forces 13 101 10 [2,1,0,7,0,0,5,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92448 : Forces 13 101 10 [2,1,9,7,0,0,5,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237457 : Forces 13 101 12 [2,1,0,7,9,0,5,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237458 : Forces 13 101 12 [2,1,11,7,9,0,5,0,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step237459 : Forces 13 101 12 [2,1,0,7,9,11,5,0,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step237460 : Forces 13 101 12 [2,1,0,7,9,0,5,11,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332944 : Forces 13 101 13 [2,1,0,7,9,0,5,0,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332945 : Forces 13 101 13 [2,1,12,7,9,0,5,0,11,8,6,4] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step395842 : Forces 13 101 14 [2,1,0,7,9,12,5,0,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395843 : Forces 13 101 14 [2,1,13,7,9,12,5,0,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395844 : Forces 13 101 14 [2,1,0,7,9,12,5,13,11,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step332946 : Forces 13 101 13 [2,1,0,7,9,12,5,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step395842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332947 : Forces 13 101 13 [2,1,0,7,9,0,5,12,11,8,6,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step237461 : Forces 13 101 12 [2,1,0,7,9,0,5,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step332944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332945⟩, True.intro⟩, True.intro⟩, step332946⟩, True.intro⟩, step332947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155668 : Forces 13 101 11 [2,1,0,7,9,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step237457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237458⟩, True.intro⟩, True.intro⟩, step237459⟩, True.intro⟩, step237460⟩, step237461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92449 : Forces 13 101 10 [2,1,0,7,9,0,5,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155668
  decide +kernel

theorem step92450 : Forces 13 101 10 [2,1,0,7,0,9,5,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step92451 : Forces 13 101 10 [2,1,0,7,0,0,5,9,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92452 : Forces 13 101 10 [2,1,0,7,0,0,5,0,9,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44863 : Forces 13 101 9 [2,1,0,7,0,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step92447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92448⟩, True.intro⟩, step92449⟩, step92450⟩, True.intro⟩, step92451⟩, step92452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19898 : Forces 13 101 8 [2,1,0,7,0,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44858⟩, True.intro⟩, step44859⟩, step44860⟩, True.intro⟩, step44861⟩, step44862⟩, step44863⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
