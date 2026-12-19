import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19720 : Forces 13 101 8 [2,1,0,5,0,0,0,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step19721 : Forces 13 101 8 [2,1,7,5,0,0,0,6,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step19722 : Forces 13 101 8 [2,1,0,5,7,0,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step44304 : Forces 13 101 9 [2,1,0,5,0,7,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44305 : Forces 13 101 9 [2,1,8,5,0,7,0,6,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step44306 : Forces 13 101 9 [2,1,0,5,8,7,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44307 : Forces 13 101 9 [2,1,0,5,0,7,8,6,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44308 : Forces 13 101 9 [2,1,0,5,0,7,0,6,8,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x659314918a41324e62239482c518828c2),(417,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step44309 : Forces 13 101 9 [2,1,0,5,0,7,0,6,0,8,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step91325 : Forces 13 101 10 [2,1,0,5,0,7,0,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91326 : Forces 13 101 10 [2,1,9,5,0,7,0,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91327 : Forces 13 101 10 [2,1,0,5,9,7,0,6,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91328 : Forces 13 101 10 [2,1,0,5,0,7,9,6,0,0,8,4] [] Required := by
  refine priced 10004 [(455,p 0x1964c4a05a4e292622414834618830c2),(606,p 0xcae525025271e314824418820c2),(151,p 0x65525281a314824418820c2)] ?_
  decide +kernel

theorem step91329 : Forces 13 101 10 [2,1,0,5,0,7,0,6,9,0,8,4] [] Required := by
  refine priced 10003 [(546,p 0x19314918a41728e622414834618830c2),(29,p 0x19314918a41524e622414834618830c2),(402,p 0x19314914a41320e61a314824418820c2),(115,p 0xb94a49320e61a294824418820c2)] ?_
  decide +kernel

theorem step154881 : Forces 13 101 11 [2,1,0,5,0,7,0,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154882 : Forces 13 101 11 [2,1,10,5,0,7,0,6,0,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step154883 : Forces 13 101 11 [2,1,0,5,10,7,0,6,0,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step154884 : Forces 13 101 11 [2,1,0,5,0,7,10,6,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step154885 : Forces 13 101 11 [2,1,0,5,0,7,0,6,10,9,8,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step91330 : Forces 13 101 10 [2,1,0,5,0,7,0,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step154881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154882⟩, True.intro⟩, step154883⟩, True.intro⟩, step154884⟩, True.intro⟩, step154885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44310 : Forces 13 101 9 [2,1,0,5,0,7,0,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step91325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91326⟩, True.intro⟩, step91327⟩, True.intro⟩, step91328⟩, True.intro⟩, step91329⟩, step91330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19723 : Forces 13 101 8 [2,1,0,5,0,7,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44305⟩, True.intro⟩, step44306⟩, True.intro⟩, step44307⟩, True.intro⟩, step44308⟩, step44309⟩, step44310⟩, True.intro⟩
  decide +kernel

theorem step44311 : Forces 13 101 9 [2,1,0,5,0,0,7,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step44312 : Forces 13 101 9 [2,1,8,5,0,0,7,6,0,0,0,4] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step44313 : Forces 13 101 9 [2,1,0,5,8,0,7,6,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step44314 : Forces 13 101 9 [2,1,0,5,0,8,7,6,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44315 : Forces 13 101 9 [2,1,0,5,0,0,7,6,8,0,0,4] [] Required := by
  refine priced 10000 [(268,p 0x659314918a40c51caa2414834518828c2),(17,p 0x32c98a48c5209a2394834518828c2),(453,p 0x32c98a48c5209a239482c518828c2),(17,p 0x32c98a48c52089e31482c518828c2),(470,p 0x1964a52489a314824418820c2),(25,p 0x32629434b14a41220c4),(59,p 0x64c528318c)] ?_
  decide +kernel

theorem step44316 : Forces 13 101 9 [2,1,0,5,0,0,7,6,0,8,0,4] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c96940a49c9a241482c518828c2),(333,p 0x64c5a8a94940949c89e314824418820c2),(333,p 0x64c5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step91331 : Forces 13 101 10 [2,1,0,5,0,0,7,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91332 : Forces 13 101 10 [2,1,9,5,0,0,7,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91333 : Forces 13 101 10 [2,1,0,5,9,0,7,6,0,0,8,4] [] Required := by
  refine priced 10000 [(370,p 0x1964c4a04a4e4c831441882c518828c2),(371,p 0x1964c4a04a4e4c831439882c518828c2),(370,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91334 : Forces 13 101 10 [2,1,0,5,0,9,7,6,0,0,8,4] [] Required := by
  refine priced 10002 [(476,p 0x1964b4a0524e25262241482c518828c2),(714,p 0xcae525025271e314824418820c2),(239,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step91335 : Forces 13 101 10 [2,1,0,5,0,0,7,6,9,0,8,4] [] Required := by
  refine priced 10002 [(159,p 0x19314918a40b51c9a239482c518828c2),(635,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step154886 : Forces 13 101 11 [2,1,0,5,0,0,7,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154887 : Forces 13 101 11 [2,1,10,5,0,0,7,6,0,9,8,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step154888 : Forces 13 101 11 [2,1,0,5,10,0,7,6,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step154889 : Forces 13 101 11 [2,1,0,5,0,10,7,6,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step154890 : Forces 13 101 11 [2,1,0,5,0,0,7,6,10,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step91336 : Forces 13 101 10 [2,1,0,5,0,0,7,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step154886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154887⟩, True.intro⟩, step154888⟩, step154889⟩, True.intro⟩, True.intro⟩, step154890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44317 : Forces 13 101 9 [2,1,0,5,0,0,7,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step91331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91332⟩, True.intro⟩, step91333⟩, step91334⟩, True.intro⟩, True.intro⟩, step91335⟩, step91336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19724 : Forces 13 101 8 [2,1,0,5,0,0,7,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44312⟩, True.intro⟩, step44313⟩, step44314⟩, True.intro⟩, True.intro⟩, step44315⟩, step44316⟩, step44317⟩, True.intro⟩
  decide +kernel

theorem step19725 : Forces 13 101 8 [2,1,0,5,0,0,0,6,7,0,0,4] [] Required := by
  refine priced 10001 [(541,p 0xcb2629231482a9a2394834518828c2),(270,p 0xcb2629231482a9a239482c518828c2),(270,p 0xcb2629229482699a31482c418820c2),(270,p 0x62d63c631818c6),(271,p 0xc5ac318c)] ?_
  decide +kernel

theorem step44318 : Forces 13 101 9 [2,1,0,5,0,0,0,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44319 : Forces 13 101 9 [2,1,8,5,0,0,0,6,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step44320 : Forces 13 101 9 [2,1,0,5,8,0,0,6,0,7,0,4] [] Required := by
  refine priced 9999 [(278,p 0x64c5a8c9894134c831441882c518828c2),(555,p 0x64c5a8c9894134c831439882c518828c2),(278,p 0x64c5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step44321 : Forces 13 101 9 [2,1,0,5,0,8,0,6,0,7,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step44322 : Forces 13 101 9 [2,1,0,5,0,0,8,6,0,7,0,4] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8c98940a49c9a241482c518828c2),(513,p 0x3262d45494a089a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step44323 : Forces 13 101 9 [2,1,0,5,0,0,0,6,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step91337 : Forces 13 101 10 [2,1,0,5,0,0,0,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step91338 : Forces 13 101 10 [2,1,9,5,0,0,0,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91339 : Forces 13 101 10 [2,1,0,5,9,0,0,6,0,7,8,4] [] Required := by
  refine priced 10002 [(175,p 0xc9894154c8314418834618830c2),(351,p 0xc9894154c831441882c518828c2),(527,p 0xc96941344831439882c518828c2)] ?_
  decide +kernel

theorem step154891 : Forces 13 101 11 [2,1,0,5,0,9,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154892 : Forces 13 101 11 [2,1,10,5,0,9,0,6,0,7,8,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step154893 : Forces 13 101 11 [2,1,0,5,10,9,0,6,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step154894 : Forces 13 101 11 [2,1,0,5,0,9,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step154895 : Forces 13 101 11 [2,1,0,5,0,9,0,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91340 : Forces 13 101 10 [2,1,0,5,0,9,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step154891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154892⟩, True.intro⟩, step154893⟩, True.intro⟩, step154894⟩, True.intro⟩, step154895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91341 : Forces 13 101 10 [2,1,0,5,0,0,9,6,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91342 : Forces 13 101 10 [2,1,0,5,0,0,0,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44324 : Forces 13 101 9 [2,1,0,5,0,0,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step91337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91338⟩, True.intro⟩, step91339⟩, step91340⟩, step91341⟩, True.intro⟩, step91342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19726 : Forces 13 101 8 [2,1,0,5,0,0,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step44318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44319⟩, True.intro⟩, step44320⟩, step44321⟩, step44322⟩, True.intro⟩, step44323⟩, True.intro⟩, step44324⟩, True.intro⟩
  decide +kernel

theorem step44325 : Forces 13 101 9 [2,1,0,5,0,0,0,6,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44326 : Forces 13 101 9 [2,1,8,5,0,0,0,6,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44327 : Forces 13 101 9 [2,1,0,5,8,0,0,6,0,0,7,4] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step91343 : Forces 13 101 10 [2,1,0,5,0,8,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91344 : Forces 13 101 10 [2,1,9,5,0,8,0,6,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step91345 : Forces 13 101 10 [2,1,0,5,9,8,0,6,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step154896 : Forces 13 101 11 [2,1,0,5,0,8,9,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step154897 : Forces 13 101 11 [2,1,10,5,0,8,9,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154898 : Forces 13 101 11 [2,1,0,5,10,8,9,6,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step154899 : Forces 13 101 11 [2,1,0,5,0,8,9,6,10,0,7,4] [] Required := by
  refine priced 10000 [(758,p 0x64c524629029472239482c518828c2),(151,p 0x3262922d482239482c518828c2),(303,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step154900 : Forces 13 101 11 [2,1,0,5,0,8,9,6,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step91346 : Forces 13 101 10 [2,1,0,5,0,8,9,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step154896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154897⟩, True.intro⟩, step154898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154899⟩, step154900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91347 : Forces 13 101 10 [2,1,0,5,0,8,0,6,9,0,7,4] [] Required := by
  refine priced 10002 [(167,p 0x19314918a41524e622394834618830c2),(666,p 0x19314918a41524e62239482c518828c2),(167,p 0x192d4914a41320e61a314824418820c2),(167,p 0xc94a49320e61a294824418820c2)] ?_
  decide +kernel

theorem step154901 : Forces 13 101 11 [2,1,0,5,0,8,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154902 : Forces 13 101 11 [2,1,10,5,0,8,0,6,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154903 : Forces 13 101 11 [2,1,0,5,10,8,0,6,0,9,7,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step154904 : Forces 13 101 11 [2,1,0,5,0,8,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step154905 : Forces 13 101 11 [2,1,0,5,0,8,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91348 : Forces 13 101 10 [2,1,0,5,0,8,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step154901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154902⟩, True.intro⟩, step154903⟩, True.intro⟩, step154904⟩, True.intro⟩, step154905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44328 : Forces 13 101 9 [2,1,0,5,0,8,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step91343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91344⟩, True.intro⟩, step91345⟩, True.intro⟩, step91346⟩, True.intro⟩, step91347⟩, step91348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91349 : Forces 13 101 10 [2,1,0,5,0,0,8,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91350 : Forces 13 101 10 [2,1,9,5,0,0,8,6,0,0,7,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step91351 : Forces 13 101 10 [2,1,0,5,9,0,8,6,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step154906 : Forces 13 101 11 [2,1,0,5,0,9,8,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step154907 : Forces 13 101 11 [2,1,10,5,0,9,8,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154908 : Forces 13 101 11 [2,1,0,5,10,9,8,6,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step154909 : Forces 13 101 11 [2,1,0,5,0,9,8,6,10,0,7,4] [] Required := by
  refine priced 10000 [(152,p 0x64c52462902d472239482c518828c2),(757,p 0x64c5245a9029472239482c518828c2),(303,p 0x192d491a294824418820c2)] ?_
  decide +kernel

theorem step154910 : Forces 13 101 11 [2,1,0,5,0,9,8,6,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step91352 : Forces 13 101 10 [2,1,0,5,0,9,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step154906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154907⟩, True.intro⟩, step154908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154909⟩, step154910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91353 : Forces 13 101 10 [2,1,0,5,0,0,8,6,9,0,7,4] [] Required := by
  refine priced 10002 [(159,p 0x19314918a40b51c9a239482c518828c2),(635,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step154911 : Forces 13 101 11 [2,1,0,5,0,0,8,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154912 : Forces 13 101 11 [2,1,10,5,0,0,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154913 : Forces 13 101 11 [2,1,0,5,10,0,8,6,0,9,7,4] [] Required := by
  refine priced 10000 [(139,p 0x64c4a05a4e4c831441882c518828c2),(417,p 0x64b4a0524e4c831441882c518828c2),(138,p 0x64b4a0524e44831439882c518828c2),(417,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step332297 : Forces 13 101 13 [2,1,0,5,0,10,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332298 : Forces 13 101 13 [2,1,12,5,0,10,8,6,0,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step395676 : Forces 13 101 14 [2,1,0,5,12,10,8,6,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395677 : Forces 13 101 14 [2,1,13,5,12,10,8,6,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395678 : Forces 13 101 14 [2,1,0,5,12,10,8,6,13,9,7,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step332299 : Forces 13 101 13 [2,1,0,5,12,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step395676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332300 : Forces 13 101 13 [2,1,0,5,0,10,8,6,12,9,7,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step236739 : Forces 13 101 12 [2,1,0,5,0,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step332297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332298⟩, True.intro⟩, step332299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154914 : Forces 13 101 11 [2,1,0,5,0,10,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step236739
  decide +kernel

theorem step154915 : Forces 13 101 11 [2,1,0,5,0,0,8,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91354 : Forces 13 101 10 [2,1,0,5,0,0,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step154911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154912⟩, True.intro⟩, step154913⟩, step154914⟩, True.intro⟩, True.intro⟩, step154915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44329 : Forces 13 101 9 [2,1,0,5,0,0,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step91349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91350⟩, True.intro⟩, step91351⟩, step91352⟩, True.intro⟩, True.intro⟩, step91353⟩, step91354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44330 : Forces 13 101 9 [2,1,0,5,0,0,0,6,8,0,7,4] [] Required := by
  refine priced 10000 [(256,p 0x32629231482a9a2394834618830c2),(513,p 0x32629231482a9a239482c518828c2),(385,p 0x325a9229482699a314824418820c2)] ?_
  decide +kernel

theorem step91355 : Forces 13 101 10 [2,1,0,5,0,0,0,6,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step91356 : Forces 13 101 10 [2,1,9,5,0,0,0,6,0,8,7,4] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step91357 : Forces 13 101 10 [2,1,0,5,9,0,0,6,0,8,7,4] [] Required := by
  refine priced 10002 [(175,p 0xc9894154c8314418834618830c2),(351,p 0xc9894154c831441882c518828c2),(527,p 0xc96941344831439882c518828c2)] ?_
  decide +kernel

theorem step154916 : Forces 13 101 11 [2,1,0,5,0,9,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154917 : Forces 13 101 11 [2,1,10,5,0,9,0,6,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154918 : Forces 13 101 11 [2,1,0,5,10,9,0,6,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step154919 : Forces 13 101 11 [2,1,0,5,0,9,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step154920 : Forces 13 101 11 [2,1,0,5,0,9,0,6,10,8,7,4] [] Required := by
  refine priced 10002 [(556,p 0x1320e61e314824418820c2),(1111,p 0x1120e61a314824418820c2),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step91358 : Forces 13 101 10 [2,1,0,5,0,9,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step154916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154917⟩, True.intro⟩, step154918⟩, True.intro⟩, step154919⟩, True.intro⟩, step154920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91359 : Forces 13 101 10 [2,1,0,5,0,0,9,6,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91360 : Forces 13 101 10 [2,1,0,5,0,0,0,6,9,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44331 : Forces 13 101 9 [2,1,0,5,0,0,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step91355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91356⟩, True.intro⟩, step91357⟩, step91358⟩, step91359⟩, True.intro⟩, step91360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19727 : Forces 13 101 8 [2,1,0,5,0,0,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step44325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44326⟩, True.intro⟩, step44327⟩, step44328⟩, step44329⟩, True.intro⟩, step44330⟩, step44331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8980 : Forces 13 101 7 [2,1,0,5,0,0,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step19720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19721⟩, True.intro⟩, step19722⟩, step19723⟩, step19724⟩, True.intro⟩, step19725⟩, step19726⟩, step19727⟩, True.intro⟩
  decide +kernel

theorem step8981 : Forces 13 101 7 [2,1,0,5,0,0,0,0,6,0,0,4] [] Required := by
  refine priced 9997 [(588,p 0x1964c524baa99e39482c518828c2),(588,p 0x1964c524ba699e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

end Pure13L101
