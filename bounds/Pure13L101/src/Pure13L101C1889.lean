import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45942 : Forces 13 101 9 [3,1,0,5,0,7,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45943 : Forces 13 101 9 [3,1,8,5,0,7,0,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65931493299273111ca40a51852882942),(1,p 0xcb262924d320e61e3148),(1,p 0x3262944d11ce61a2948)] ?_
  decide +kernel

theorem step45944 : Forces 13 101 9 [3,1,0,5,8,7,0,0,6,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step45945 : Forces 13 101 9 [3,1,0,5,0,7,8,0,6,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45946 : Forces 13 101 9 [3,1,0,5,0,7,0,8,6,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step45947 : Forces 13 101 9 [3,1,0,5,0,7,0,0,6,8,0,2] [] Required := by
  refine priced 10000 [(435,p 0x64c5a862d265524e622394834618828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step94258 : Forces 13 101 10 [3,1,0,5,0,7,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94259 : Forces 13 101 10 [3,1,9,5,0,7,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step241911 : Forces 13 101 12 [3,1,0,5,9,7,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step241912 : Forces 13 101 12 [3,1,11,5,9,7,0,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step241913 : Forces 13 101 12 [3,1,0,5,9,7,11,0,6,0,8,2] [] Required := by
  refine priced 10004 [(625,p 0xc98a4992907128309414420834618830c2),(313,p 0x32629254941c420c2c518820c2)] ?_
  decide +kernel

theorem step241914 : Forces 13 101 12 [3,1,0,5,9,7,0,11,6,0,8,2] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step241915 : Forces 13 101 12 [3,1,0,5,9,7,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step158439 : Forces 13 101 11 [3,1,0,5,9,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step241911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241913⟩, step241914⟩, True.intro⟩, step241915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94260 : Forces 13 101 10 [3,1,0,5,9,7,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158439
  decide +kernel

theorem step241916 : Forces 13 101 12 [3,1,0,5,0,7,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241917 : Forces 13 101 12 [3,1,11,5,0,7,9,0,6,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step241918 : Forces 13 101 12 [3,1,0,5,11,7,9,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337457 : Forces 13 101 13 [3,1,0,5,0,7,9,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337458 : Forces 13 101 13 [3,1,12,5,0,7,9,11,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337459 : Forces 13 101 13 [3,1,0,5,12,7,9,11,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337460 : Forces 13 101 13 [3,1,0,5,0,7,9,11,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step241919 : Forces 13 101 12 [3,1,0,5,0,7,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step337457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337458⟩, True.intro⟩, step337459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241920 : Forces 13 101 12 [3,1,0,5,0,7,9,0,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158440 : Forces 13 101 11 [3,1,0,5,0,7,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step241916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241917⟩, True.intro⟩, step241918⟩, True.intro⟩, True.intro⟩, step241919⟩, True.intro⟩, step241920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94261 : Forces 13 101 10 [3,1,0,5,0,7,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158440
  decide +kernel

theorem step241921 : Forces 13 101 12 [3,1,0,5,0,7,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241922 : Forces 13 101 12 [3,1,11,5,0,7,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step241923 : Forces 13 101 12 [3,1,0,5,11,7,0,9,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step337461 : Forces 13 101 13 [3,1,0,5,0,7,11,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337462 : Forces 13 101 13 [3,1,12,5,0,7,11,9,6,0,8,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step337463 : Forces 13 101 13 [3,1,0,5,12,7,11,9,6,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step337464 : Forces 13 101 13 [3,1,0,5,0,7,11,9,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step241924 : Forces 13 101 12 [3,1,0,5,0,7,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step337461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337462⟩, True.intro⟩, step337463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241925 : Forces 13 101 12 [3,1,0,5,0,7,0,9,6,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158441 : Forces 13 101 11 [3,1,0,5,0,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step241921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241922⟩, True.intro⟩, step241923⟩, True.intro⟩, step241924⟩, True.intro⟩, True.intro⟩, step241925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94262 : Forces 13 101 10 [3,1,0,5,0,7,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158441
  decide +kernel

theorem step94263 : Forces 13 101 10 [3,1,0,5,0,7,0,0,6,9,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45948 : Forces 13 101 9 [3,1,0,5,0,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step94258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94259⟩, True.intro⟩, step94260⟩, True.intro⟩, step94261⟩, step94262⟩, True.intro⟩, step94263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20222 : Forces 13 101 8 [3,1,0,5,0,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step45942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45943⟩, True.intro⟩, step45944⟩, True.intro⟩, step45945⟩, step45946⟩, True.intro⟩, step45947⟩, step45948⟩, True.intro⟩
  decide +kernel

theorem step45949 : Forces 13 101 9 [3,1,0,5,0,0,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45950 : Forces 13 101 9 [3,1,8,5,0,0,7,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4d11ca40a51852882942),(1,p 0xcb262924c941c89e3148),(1,p 0x3262944c841c79a2948)] ?_
  decide +kernel

theorem step45951 : Forces 13 101 9 [3,1,0,5,8,0,7,0,6,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step45952 : Forces 13 101 9 [3,1,0,5,0,8,7,0,6,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45953 : Forces 13 101 9 [3,1,0,5,0,0,7,8,6,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step45954 : Forces 13 101 9 [3,1,0,5,0,0,7,0,6,8,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step94264 : Forces 13 101 10 [3,1,0,5,0,0,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step94265 : Forces 13 101 10 [3,1,9,5,0,0,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94266 : Forces 13 101 10 [3,1,0,5,9,0,7,0,6,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0x19314932520e4c831439882c518828c2),(588,p 0x1931492a4a0e44731439882c518820c2),(589,p 0x318c)] ?_
  decide +kernel

theorem step241926 : Forces 13 101 12 [3,1,0,5,0,9,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241927 : Forces 13 101 12 [3,1,11,5,0,9,7,0,6,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step241928 : Forces 13 101 12 [3,1,0,5,11,9,7,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337465 : Forces 13 101 13 [3,1,0,5,0,9,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337466 : Forces 13 101 13 [3,1,12,5,0,9,7,11,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337467 : Forces 13 101 13 [3,1,0,5,12,9,7,11,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337468 : Forces 13 101 13 [3,1,0,5,0,9,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step241929 : Forces 13 101 12 [3,1,0,5,0,9,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step337465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337466⟩, True.intro⟩, step337467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241930 : Forces 13 101 12 [3,1,0,5,0,9,7,0,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158442 : Forces 13 101 11 [3,1,0,5,0,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step241926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241927⟩, True.intro⟩, step241928⟩, True.intro⟩, True.intro⟩, step241929⟩, True.intro⟩, step241930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94267 : Forces 13 101 10 [3,1,0,5,0,9,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158442
  decide +kernel

theorem step241931 : Forces 13 101 12 [3,1,0,5,0,0,7,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241932 : Forces 13 101 12 [3,1,11,5,0,0,7,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step241933 : Forces 13 101 12 [3,1,0,5,11,0,7,9,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337469 : Forces 13 101 13 [3,1,0,5,0,11,7,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337470 : Forces 13 101 13 [3,1,12,5,0,11,7,9,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step337471 : Forces 13 101 13 [3,1,0,5,12,11,7,9,6,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step337472 : Forces 13 101 13 [3,1,0,5,0,11,7,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step241934 : Forces 13 101 12 [3,1,0,5,0,11,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step337469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337470⟩, True.intro⟩, step337471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241935 : Forces 13 101 12 [3,1,0,5,0,0,7,9,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step158443 : Forces 13 101 11 [3,1,0,5,0,0,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step241931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241932⟩, True.intro⟩, step241933⟩, step241934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94268 : Forces 13 101 10 [3,1,0,5,0,0,7,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158443
  decide +kernel

theorem step94269 : Forces 13 101 10 [3,1,0,5,0,0,7,0,6,9,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45955 : Forces 13 101 9 [3,1,0,5,0,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step94264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94265⟩, True.intro⟩, step94266⟩, step94267⟩, True.intro⟩, step94268⟩, True.intro⟩, step94269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20223 : Forces 13 101 8 [3,1,0,5,0,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step45949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45950⟩, True.intro⟩, step45951⟩, step45952⟩, True.intro⟩, step45953⟩, True.intro⟩, step45954⟩, step45955⟩, True.intro⟩
  decide +kernel

theorem step45956 : Forces 13 101 9 [3,1,0,5,0,0,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step45957 : Forces 13 101 9 [3,1,8,5,0,0,0,7,6,0,0,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step45958 : Forces 13 101 9 [3,1,0,5,8,0,0,7,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step45959 : Forces 13 101 9 [3,1,0,5,0,8,0,7,6,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step45960 : Forces 13 101 9 [3,1,0,5,0,0,8,7,6,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step45961 : Forces 13 101 9 [3,1,0,5,0,0,0,7,6,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step94270 : Forces 13 101 10 [3,1,0,5,0,0,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step94271 : Forces 13 101 10 [3,1,9,5,0,0,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94272 : Forces 13 101 10 [3,1,0,5,9,0,0,7,6,0,8,2] [] Required := by
  refine priced 10001 [(571,p 0x19314918a4134c831439882c518828c2),(286,p 0x19314918a4134c731431882c518828c2),(286,p 0x19314916a4134c731431882c518820c2),(857,p 0x1e318c)] ?_
  decide +kernel

theorem step241936 : Forces 13 101 12 [3,1,0,5,0,9,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241937 : Forces 13 101 12 [3,1,11,5,0,9,0,7,6,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step241938 : Forces 13 101 12 [3,1,0,5,11,9,0,7,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step337473 : Forces 13 101 13 [3,1,0,5,0,9,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337474 : Forces 13 101 13 [3,1,12,5,0,9,11,7,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step337475 : Forces 13 101 13 [3,1,0,5,12,9,11,7,6,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step337476 : Forces 13 101 13 [3,1,0,5,0,9,11,7,6,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step241939 : Forces 13 101 12 [3,1,0,5,0,9,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step337473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337474⟩, True.intro⟩, step337475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241940 : Forces 13 101 12 [3,1,0,5,0,9,0,7,6,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158444 : Forces 13 101 11 [3,1,0,5,0,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step241936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241937⟩, True.intro⟩, step241938⟩, True.intro⟩, step241939⟩, True.intro⟩, True.intro⟩, step241940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94273 : Forces 13 101 10 [3,1,0,5,0,9,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158444
  decide +kernel

theorem step94274 : Forces 13 101 10 [3,1,0,5,0,0,9,7,6,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step94275 : Forces 13 101 10 [3,1,0,5,0,0,0,7,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45962 : Forces 13 101 9 [3,1,0,5,0,0,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step94270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94271⟩, True.intro⟩, step94272⟩, step94273⟩, step94274⟩, True.intro⟩, True.intro⟩, step94275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20224 : Forces 13 101 8 [3,1,0,5,0,0,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step45956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45957⟩, True.intro⟩, step45958⟩, step45959⟩, step45960⟩, True.intro⟩, True.intro⟩, step45961⟩, step45962⟩, True.intro⟩
  decide +kernel

theorem step20225 : Forces 13 101 8 [3,1,0,5,0,0,0,0,6,7,0,2] [] Required := by
  refine priced 9999 [(833,p 0xc98b50c5a4caa99e39482c518828c2),(417,p 0xc98b50c5a4aa279e394824418820c2),(833,p 0xb5ac318c)] ?_
  decide +kernel

end Pure13L101
