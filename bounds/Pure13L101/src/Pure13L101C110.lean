import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23411 : Forces 13 101 9 [1,2,0,6,0,5,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23412 : Forces 13 101 9 [1,2,8,6,0,5,0,0,0,7,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step23413 : Forces 13 101 9 [1,2,0,6,8,5,0,0,0,7,0,4] [] Required := by
  refine priced 10002 [(526,p 0x64c5a8cb2b94730839441c834618830c2),(176,p 0x64c5a8caa890730739439c82c518828c2),(351,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step52344 : Forces 13 101 10 [1,2,0,6,0,5,8,0,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52345 : Forces 13 101 10 [1,2,9,6,0,5,8,0,0,7,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step52346 : Forces 13 101 10 [1,2,0,6,9,5,8,0,0,7,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step103284 : Forces 13 101 11 [1,2,0,6,0,5,8,9,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103285 : Forces 13 101 11 [1,2,10,6,0,5,8,9,0,7,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103286 : Forces 13 101 11 [1,2,0,6,10,5,8,9,0,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c98940a49c4a4c34618830c2),(334,p 0x64c5a8c98940949c4a4c2c518828c2),(333,p 0x64c5a8c96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step103287 : Forces 13 101 11 [1,2,0,6,0,5,8,9,10,7,0,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step103288 : Forces 13 101 11 [1,2,0,6,0,5,8,9,0,7,10,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step52347 : Forces 13 101 10 [1,2,0,6,0,5,8,9,0,7,0,4] [] Required := by
  refine splitGap ?_ step103284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103285⟩, True.intro⟩, step103286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103287⟩, True.intro⟩, step103288⟩, True.intro⟩
  decide +kernel

theorem step52348 : Forces 13 101 10 [1,2,0,6,0,5,8,0,9,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52349 : Forces 13 101 10 [1,2,0,6,0,5,8,0,0,7,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23414 : Forces 13 101 9 [1,2,0,6,0,5,8,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step52344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52345⟩, True.intro⟩, step52346⟩, True.intro⟩, True.intro⟩, step52347⟩, step52348⟩, True.intro⟩, step52349⟩, True.intro⟩
  decide +kernel

theorem step52350 : Forces 13 101 10 [1,2,0,6,0,5,0,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52351 : Forces 13 101 10 [1,2,9,6,0,5,0,8,0,7,0,4] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step52352 : Forces 13 101 10 [1,2,0,6,9,5,0,8,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52353 : Forces 13 101 10 [1,2,0,6,0,5,9,8,0,7,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step52354 : Forces 13 101 10 [1,2,0,6,0,5,0,8,9,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step103289 : Forces 13 101 11 [1,2,0,6,0,5,0,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103290 : Forces 13 101 11 [1,2,10,6,0,5,0,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103291 : Forces 13 101 11 [1,2,0,6,10,5,0,8,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step169238 : Forces 13 101 12 [1,2,0,6,0,5,10,8,0,7,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169239 : Forces 13 101 12 [1,2,11,6,0,5,10,8,0,7,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169240 : Forces 13 101 12 [1,2,0,6,11,5,10,8,0,7,9,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step169241 : Forces 13 101 12 [1,2,0,6,0,5,10,8,11,7,9,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step103292 : Forces 13 101 11 [1,2,0,6,0,5,10,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step169238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169239⟩, True.intro⟩, step169240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103293 : Forces 13 101 11 [1,2,0,6,0,5,0,8,10,7,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52355 : Forces 13 101 10 [1,2,0,6,0,5,0,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step103289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103290⟩, True.intro⟩, step103291⟩, True.intro⟩, step103292⟩, True.intro⟩, step103293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23415 : Forces 13 101 9 [1,2,0,6,0,5,0,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step52350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52351⟩, True.intro⟩, step52352⟩, True.intro⟩, step52353⟩, True.intro⟩, step52354⟩, True.intro⟩, step52355⟩, True.intro⟩
  decide +kernel

theorem step23416 : Forces 13 101 9 [1,2,0,6,0,5,0,0,8,7,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step52356 : Forces 13 101 10 [1,2,0,6,0,5,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52357 : Forces 13 101 10 [1,2,9,6,0,5,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52358 : Forces 13 101 10 [1,2,0,6,9,5,0,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103294 : Forces 13 101 11 [1,2,0,6,0,5,9,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103295 : Forces 13 101 11 [1,2,10,6,0,5,9,0,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103296 : Forces 13 101 11 [1,2,0,6,10,5,9,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103297 : Forces 13 101 11 [1,2,0,6,0,5,9,10,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103298 : Forces 13 101 11 [1,2,0,6,0,5,9,0,10,7,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52359 : Forces 13 101 10 [1,2,0,6,0,5,9,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step103294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103295⟩, True.intro⟩, step103296⟩, True.intro⟩, True.intro⟩, step103297⟩, step103298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103299 : Forces 13 101 11 [1,2,0,6,0,5,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103300 : Forces 13 101 11 [1,2,10,6,0,5,0,9,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103301 : Forces 13 101 11 [1,2,0,6,10,5,0,9,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103302 : Forces 13 101 11 [1,2,0,6,0,5,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103303 : Forces 13 101 11 [1,2,0,6,0,5,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52360 : Forces 13 101 10 [1,2,0,6,0,5,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step103299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103300⟩, True.intro⟩, step103301⟩, True.intro⟩, step103302⟩, True.intro⟩, step103303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103304 : Forces 13 101 11 [1,2,0,6,0,5,0,0,9,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103305 : Forces 13 101 11 [1,2,10,6,0,5,0,0,9,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103306 : Forces 13 101 11 [1,2,0,6,10,5,0,0,9,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103307 : Forces 13 101 11 [1,2,0,6,0,5,10,0,9,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103308 : Forces 13 101 11 [1,2,0,6,0,5,0,10,9,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52361 : Forces 13 101 10 [1,2,0,6,0,5,0,0,9,7,8,4] [] Required := by
  refine splitGap ?_ step103304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103305⟩, True.intro⟩, step103306⟩, True.intro⟩, step103307⟩, step103308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23417 : Forces 13 101 9 [1,2,0,6,0,5,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step52356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52357⟩, True.intro⟩, step52358⟩, True.intro⟩, step52359⟩, step52360⟩, step52361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10779 : Forces 13 101 8 [1,2,0,6,0,5,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23412⟩, True.intro⟩, step23413⟩, True.intro⟩, step23414⟩, step23415⟩, step23416⟩, True.intro⟩, step23417⟩, True.intro⟩
  decide +kernel

theorem step23418 : Forces 13 101 9 [1,2,0,6,0,5,0,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23419 : Forces 13 101 9 [1,2,8,6,0,5,0,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step23420 : Forces 13 101 9 [1,2,0,6,8,5,0,0,0,0,7,4] [] Required := by
  refine priced 10002 [(667,p 0x32cb2a92730839441c834618830c2),(333,p 0x32caa890730739439c824418820c2),(333,p 0xba689e39cc),(334,p 0x2a4a52)] ?_
  decide +kernel

theorem step52362 : Forces 13 101 10 [1,2,0,6,0,5,8,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52363 : Forces 13 101 10 [1,2,9,6,0,5,8,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52364 : Forces 13 101 10 [1,2,0,6,9,5,8,0,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step103309 : Forces 13 101 11 [1,2,0,6,0,5,8,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103310 : Forces 13 101 11 [1,2,10,6,0,5,8,9,0,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103311 : Forces 13 101 11 [1,2,0,6,10,5,8,9,0,0,7,4] [] Required := by
  refine priced 9998 [(833,p 0x32c98940a49c4a4c34618830c2),(834,p 0x2e4a52)] ?_
  decide +kernel

theorem step256770 : Forces 13 101 13 [1,2,0,6,0,5,8,9,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256771 : Forces 13 101 13 [1,2,12,6,0,5,8,9,10,0,7,4] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step256772 : Forces 13 101 13 [1,2,0,6,12,5,8,9,10,0,7,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step256773 : Forces 13 101 13 [1,2,0,6,0,5,8,9,10,12,7,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step169242 : Forces 13 101 12 [1,2,0,6,0,5,8,9,10,0,7,4] [] Required := by
  refine splitGap ?_ step256770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256771⟩, True.intro⟩, step256772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103312 : Forces 13 101 11 [1,2,0,6,0,5,8,9,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169242
  decide +kernel

theorem step103313 : Forces 13 101 11 [1,2,0,6,0,5,8,9,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step52365 : Forces 13 101 10 [1,2,0,6,0,5,8,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step103309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103310⟩, True.intro⟩, step103311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103312⟩, step103313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103314 : Forces 13 101 11 [1,2,0,6,0,5,8,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step103315 : Forces 13 101 11 [1,2,10,6,0,5,8,0,9,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103316 : Forces 13 101 11 [1,2,0,6,10,5,8,0,9,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071683094144a083c718838c2),(3,p 0x3262924c941c420c24418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step256774 : Forces 13 101 13 [1,2,0,6,0,5,8,10,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256775 : Forces 13 101 13 [1,2,12,6,0,5,8,10,9,0,7,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step256776 : Forces 13 101 13 [1,2,0,6,12,5,8,10,9,0,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step256777 : Forces 13 101 13 [1,2,0,6,0,5,8,10,9,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step169243 : Forces 13 101 12 [1,2,0,6,0,5,8,10,9,0,7,4] [] Required := by
  refine splitGap ?_ step256774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256775⟩, True.intro⟩, step256776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103317 : Forces 13 101 11 [1,2,0,6,0,5,8,10,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169243
  decide +kernel

theorem step103318 : Forces 13 101 11 [1,2,0,6,0,5,8,0,9,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52366 : Forces 13 101 10 [1,2,0,6,0,5,8,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step103314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103315⟩, True.intro⟩, step103316⟩, True.intro⟩, True.intro⟩, step103317⟩, True.intro⟩, step103318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103319 : Forces 13 101 11 [1,2,0,6,0,5,8,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103320 : Forces 13 101 11 [1,2,10,6,0,5,8,0,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step103321 : Forces 13 101 11 [1,2,0,6,10,5,8,0,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step256778 : Forces 13 101 13 [1,2,0,6,0,5,8,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256779 : Forces 13 101 13 [1,2,12,6,0,5,8,10,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step256780 : Forces 13 101 13 [1,2,0,6,12,5,8,10,0,9,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step256781 : Forces 13 101 13 [1,2,0,6,0,5,8,10,12,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169244 : Forces 13 101 12 [1,2,0,6,0,5,8,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step256778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256779⟩, True.intro⟩, step256780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103322 : Forces 13 101 11 [1,2,0,6,0,5,8,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169244
  decide +kernel

theorem step103323 : Forces 13 101 11 [1,2,0,6,0,5,8,0,10,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52367 : Forces 13 101 10 [1,2,0,6,0,5,8,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step103319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103320⟩, True.intro⟩, step103321⟩, True.intro⟩, True.intro⟩, step103322⟩, step103323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23421 : Forces 13 101 9 [1,2,0,6,0,5,8,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step52362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52363⟩, True.intro⟩, step52364⟩, True.intro⟩, True.intro⟩, step52365⟩, step52366⟩, step52367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52368 : Forces 13 101 10 [1,2,0,6,0,5,0,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52369 : Forces 13 101 10 [1,2,9,6,0,5,0,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52370 : Forces 13 101 10 [1,2,0,6,9,5,0,8,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step103324 : Forces 13 101 11 [1,2,0,6,0,5,9,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103325 : Forces 13 101 11 [1,2,10,6,0,5,9,8,0,0,7,4] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step103326 : Forces 13 101 11 [1,2,0,6,10,5,9,8,0,0,7,4] [] Required := by
  refine priced 9998 [(833,p 0x32c98940a49c4a4c34618830c2),(834,p 0x2e4a52)] ?_
  decide +kernel

theorem step256782 : Forces 13 101 13 [1,2,0,6,0,5,9,8,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256783 : Forces 13 101 13 [1,2,12,6,0,5,9,8,10,0,7,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step256784 : Forces 13 101 13 [1,2,0,6,12,5,9,8,10,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step256785 : Forces 13 101 13 [1,2,0,6,0,5,9,8,10,12,7,4] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step169245 : Forces 13 101 12 [1,2,0,6,0,5,9,8,10,0,7,4] [] Required := by
  refine splitGap ?_ step256782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256783⟩, True.intro⟩, step256784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103327 : Forces 13 101 11 [1,2,0,6,0,5,9,8,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169245
  decide +kernel

theorem step103328 : Forces 13 101 11 [1,2,0,6,0,5,9,8,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step52371 : Forces 13 101 10 [1,2,0,6,0,5,9,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step103324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103325⟩, True.intro⟩, step103326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103327⟩, step103328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103329 : Forces 13 101 11 [1,2,0,6,0,5,0,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103330 : Forces 13 101 11 [1,2,10,6,0,5,0,8,9,0,7,4] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step103331 : Forces 13 101 11 [1,2,0,6,10,5,0,8,9,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step256786 : Forces 13 101 13 [1,2,0,6,0,5,10,8,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256787 : Forces 13 101 13 [1,2,12,6,0,5,10,8,9,0,7,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step256788 : Forces 13 101 13 [1,2,0,6,12,5,10,8,9,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step256789 : Forces 13 101 13 [1,2,0,6,0,5,10,8,9,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step169246 : Forces 13 101 12 [1,2,0,6,0,5,10,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step256786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256787⟩, True.intro⟩, step256788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103332 : Forces 13 101 11 [1,2,0,6,0,5,10,8,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169246
  decide +kernel

theorem step103333 : Forces 13 101 11 [1,2,0,6,0,5,0,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52372 : Forces 13 101 10 [1,2,0,6,0,5,0,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step103329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103330⟩, True.intro⟩, step103331⟩, True.intro⟩, step103332⟩, True.intro⟩, True.intro⟩, step103333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103334 : Forces 13 101 11 [1,2,0,6,0,5,0,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103335 : Forces 13 101 11 [1,2,10,6,0,5,0,8,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step103336 : Forces 13 101 11 [1,2,0,6,10,5,0,8,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step256790 : Forces 13 101 13 [1,2,0,6,0,5,10,8,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256791 : Forces 13 101 13 [1,2,12,6,0,5,10,8,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step256792 : Forces 13 101 13 [1,2,0,6,12,5,10,8,0,9,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step256793 : Forces 13 101 13 [1,2,0,6,0,5,10,8,12,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step169247 : Forces 13 101 12 [1,2,0,6,0,5,10,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step256790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256791⟩, True.intro⟩, step256792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103337 : Forces 13 101 11 [1,2,0,6,0,5,10,8,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169247
  decide +kernel

theorem step256794 : Forces 13 101 13 [1,2,0,6,0,5,0,8,10,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step256795 : Forces 13 101 13 [1,2,12,6,0,5,0,8,10,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step256796 : Forces 13 101 13 [1,2,0,6,12,5,0,8,10,9,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step256797 : Forces 13 101 13 [1,2,0,6,0,5,12,8,10,9,7,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step169248 : Forces 13 101 12 [1,2,0,6,0,5,0,8,10,9,7,4] [] Required := by
  refine splitGap ?_ step256794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256795⟩, True.intro⟩, step256796⟩, True.intro⟩, step256797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103338 : Forces 13 101 11 [1,2,0,6,0,5,0,8,10,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169248
  decide +kernel

theorem step52373 : Forces 13 101 10 [1,2,0,6,0,5,0,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step103334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103335⟩, True.intro⟩, step103336⟩, True.intro⟩, step103337⟩, True.intro⟩, step103338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23422 : Forces 13 101 9 [1,2,0,6,0,5,0,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step52368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52369⟩, True.intro⟩, step52370⟩, True.intro⟩, step52371⟩, True.intro⟩, step52372⟩, step52373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52374 : Forces 13 101 10 [1,2,0,6,0,5,0,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52375 : Forces 13 101 10 [1,2,9,6,0,5,0,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103339 : Forces 13 101 11 [1,2,0,6,9,5,0,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103340 : Forces 13 101 11 [1,2,10,6,9,5,0,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step103341 : Forces 13 101 11 [1,2,0,6,9,5,10,0,8,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step103342 : Forces 13 101 11 [1,2,0,6,9,5,0,10,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step256798 : Forces 13 101 13 [1,2,0,6,9,5,0,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step256799 : Forces 13 101 13 [1,2,12,6,9,5,0,0,8,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step256800 : Forces 13 101 13 [1,2,0,6,9,5,12,0,8,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step256801 : Forces 13 101 13 [1,2,0,6,9,5,0,12,8,10,7,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step169249 : Forces 13 101 12 [1,2,0,6,9,5,0,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step256798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256800⟩, step256801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103343 : Forces 13 101 11 [1,2,0,6,9,5,0,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169249
  decide +kernel

theorem step52376 : Forces 13 101 10 [1,2,0,6,9,5,0,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step103339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103341⟩, step103342⟩, True.intro⟩, step103343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103344 : Forces 13 101 11 [1,2,0,6,0,5,9,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step103345 : Forces 13 101 11 [1,2,10,6,0,5,9,0,8,0,7,4] [] Required := by
  refine priced 5 [(1,p 0xc96a49321071a2948),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step256802 : Forces 13 101 13 [1,2,0,6,10,5,9,0,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256803 : Forces 13 101 13 [1,2,12,6,10,5,9,0,8,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step256804 : Forces 13 101 13 [1,2,0,6,10,5,9,12,8,0,7,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step350415 : Forces 13 101 14 [1,2,0,6,10,5,9,0,8,12,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350416 : Forces 13 101 14 [1,2,13,6,10,5,9,0,8,12,7,4] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step350417 : Forces 13 101 14 [1,2,0,6,10,5,9,13,8,12,7,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step256805 : Forces 13 101 13 [1,2,0,6,10,5,9,0,8,12,7,4] [] Required := by
  refine splitGap ?_ step350415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169250 : Forces 13 101 12 [1,2,0,6,10,5,9,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step256802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256804⟩, True.intro⟩, step256805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103346 : Forces 13 101 11 [1,2,0,6,10,5,9,0,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169250
  decide +kernel

theorem step256806 : Forces 13 101 13 [1,2,0,6,0,5,9,10,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256807 : Forces 13 101 13 [1,2,12,6,0,5,9,10,8,0,7,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step256808 : Forces 13 101 13 [1,2,0,6,12,5,9,10,8,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step256809 : Forces 13 101 13 [1,2,0,6,0,5,9,10,8,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step169251 : Forces 13 101 12 [1,2,0,6,0,5,9,10,8,0,7,4] [] Required := by
  refine splitGap ?_ step256806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256807⟩, True.intro⟩, step256808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103347 : Forces 13 101 11 [1,2,0,6,0,5,9,10,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169251
  decide +kernel

theorem step103348 : Forces 13 101 11 [1,2,0,6,0,5,9,0,8,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52377 : Forces 13 101 10 [1,2,0,6,0,5,9,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step103344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103345⟩, True.intro⟩, step103346⟩, True.intro⟩, True.intro⟩, step103347⟩, True.intro⟩, step103348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103349 : Forces 13 101 11 [1,2,0,6,0,5,0,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103350 : Forces 13 101 11 [1,2,10,6,0,5,0,9,8,0,7,4] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step103351 : Forces 13 101 11 [1,2,0,6,10,5,0,9,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step256810 : Forces 13 101 13 [1,2,0,6,0,5,10,9,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256811 : Forces 13 101 13 [1,2,12,6,0,5,10,9,8,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256812 : Forces 13 101 13 [1,2,0,6,12,5,10,9,8,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step256813 : Forces 13 101 13 [1,2,0,6,0,5,10,9,8,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step169252 : Forces 13 101 12 [1,2,0,6,0,5,10,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step256810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256811⟩, True.intro⟩, step256812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103352 : Forces 13 101 11 [1,2,0,6,0,5,10,9,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169252
  decide +kernel

theorem step103353 : Forces 13 101 11 [1,2,0,6,0,5,0,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52378 : Forces 13 101 10 [1,2,0,6,0,5,0,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step103349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103350⟩, True.intro⟩, step103351⟩, True.intro⟩, step103352⟩, True.intro⟩, True.intro⟩, step103353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103354 : Forces 13 101 11 [1,2,0,6,0,5,0,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103355 : Forces 13 101 11 [1,2,10,6,0,5,0,0,8,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step103356 : Forces 13 101 11 [1,2,0,6,10,5,0,0,8,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step103357 : Forces 13 101 11 [1,2,0,6,0,5,10,0,8,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103358 : Forces 13 101 11 [1,2,0,6,0,5,0,10,8,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step52379 : Forces 13 101 10 [1,2,0,6,0,5,0,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step103354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103355⟩, True.intro⟩, step103356⟩, True.intro⟩, step103357⟩, step103358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23423 : Forces 13 101 9 [1,2,0,6,0,5,0,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step52374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52375⟩, True.intro⟩, step52376⟩, True.intro⟩, step52377⟩, step52378⟩, True.intro⟩, step52379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52380 : Forces 13 101 10 [1,2,0,6,0,5,0,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52381 : Forces 13 101 10 [1,2,9,6,0,5,0,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52382 : Forces 13 101 10 [1,2,0,6,9,5,0,0,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103359 : Forces 13 101 11 [1,2,0,6,0,5,9,0,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103360 : Forces 13 101 11 [1,2,10,6,0,5,9,0,0,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step103361 : Forces 13 101 11 [1,2,0,6,10,5,9,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103362 : Forces 13 101 11 [1,2,0,6,0,5,9,10,0,8,7,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103363 : Forces 13 101 11 [1,2,0,6,0,5,9,0,10,8,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52383 : Forces 13 101 10 [1,2,0,6,0,5,9,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step103359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103360⟩, True.intro⟩, step103361⟩, True.intro⟩, True.intro⟩, step103362⟩, step103363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103364 : Forces 13 101 11 [1,2,0,6,0,5,0,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103365 : Forces 13 101 11 [1,2,10,6,0,5,0,9,0,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step103366 : Forces 13 101 11 [1,2,0,6,10,5,0,9,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103367 : Forces 13 101 11 [1,2,0,6,0,5,10,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103368 : Forces 13 101 11 [1,2,0,6,0,5,0,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52384 : Forces 13 101 10 [1,2,0,6,0,5,0,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step103364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103365⟩, True.intro⟩, step103366⟩, True.intro⟩, step103367⟩, True.intro⟩, step103368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103369 : Forces 13 101 11 [1,2,0,6,0,5,0,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103370 : Forces 13 101 11 [1,2,10,6,0,5,0,0,9,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step103371 : Forces 13 101 11 [1,2,0,6,10,5,0,0,9,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103372 : Forces 13 101 11 [1,2,0,6,0,5,10,0,9,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103373 : Forces 13 101 11 [1,2,0,6,0,5,0,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52385 : Forces 13 101 10 [1,2,0,6,0,5,0,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step103369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103370⟩, True.intro⟩, step103371⟩, True.intro⟩, step103372⟩, step103373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23424 : Forces 13 101 9 [1,2,0,6,0,5,0,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step52380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52381⟩, True.intro⟩, step52382⟩, True.intro⟩, step52383⟩, step52384⟩, step52385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10780 : Forces 13 101 8 [1,2,0,6,0,5,0,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step23418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23419⟩, True.intro⟩, step23420⟩, True.intro⟩, step23421⟩, step23422⟩, step23423⟩, step23424⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
