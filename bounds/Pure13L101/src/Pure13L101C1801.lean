import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19904 : Forces 13 101 8 [2,1,0,6,0,0,0,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step19905 : Forces 13 101 8 [2,1,7,6,0,0,0,5,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step19906 : Forces 13 101 8 [2,1,0,6,7,0,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step44899 : Forces 13 101 9 [2,1,0,6,0,7,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44900 : Forces 13 101 9 [2,1,8,6,0,7,0,5,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step44901 : Forces 13 101 9 [2,1,0,6,8,7,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44902 : Forces 13 101 9 [2,1,0,6,0,7,8,5,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44903 : Forces 13 101 9 [2,1,0,6,0,7,0,5,8,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x659314918a41528e622394834618830c2),(371,p 0x659314918a41324e62239482c518828c2),(370,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step44904 : Forces 13 101 9 [2,1,0,6,0,7,0,5,0,8,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step92567 : Forces 13 101 10 [2,1,0,6,0,7,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92568 : Forces 13 101 10 [2,1,9,6,0,7,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92569 : Forces 13 101 10 [2,1,0,6,9,7,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92570 : Forces 13 101 10 [2,1,0,6,0,7,9,5,0,0,8,4] [] Required := by
  refine priced 10000 [(435,p 0x1964c4a05a4e292622414834618828c2),(869,p 0xcaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step92571 : Forces 13 101 10 [2,1,0,6,0,7,0,5,9,0,8,4] [] Required := by
  refine priced 51 [(2,p 0x19314918a41524e622394834618830c2),(1,p 0x19314918a41524e62239482c518828c2),(3,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step155707 : Forces 13 101 11 [2,1,0,6,0,7,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155708 : Forces 13 101 11 [2,1,10,6,0,7,0,5,0,9,8,4] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step155709 : Forces 13 101 11 [2,1,0,6,10,7,0,5,0,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step155710 : Forces 13 101 11 [2,1,0,6,0,7,10,5,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155711 : Forces 13 101 11 [2,1,0,6,0,7,0,5,10,9,8,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step92572 : Forces 13 101 10 [2,1,0,6,0,7,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step155707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155708⟩, True.intro⟩, step155709⟩, True.intro⟩, step155710⟩, True.intro⟩, step155711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44905 : Forces 13 101 9 [2,1,0,6,0,7,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step92567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92568⟩, True.intro⟩, step92569⟩, True.intro⟩, step92570⟩, True.intro⟩, step92571⟩, step92572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19907 : Forces 13 101 8 [2,1,0,6,0,7,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step44899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44900⟩, True.intro⟩, step44901⟩, True.intro⟩, step44902⟩, True.intro⟩, step44903⟩, step44904⟩, step44905⟩, True.intro⟩
  decide +kernel

theorem step19908 : Forces 13 101 8 [2,1,0,6,0,0,7,5,0,0,0,4] [] Required := by
  refine priced 10001 [(667,p 0xcb2c98940a49c9a241482c518828c2),(333,p 0xcb2a94940949c89e314824418820c2),(333,p 0x6595494a089a294824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step19909 : Forces 13 101 8 [2,1,0,6,0,0,0,5,7,0,0,4] [] Required := by
  refine priced 10002 [(125,p 0xcb2629231482a9a239482c518828c2),(792,p 0xcb262923148269a239482c518828c2),(125,p 0xcb2629231482699a314824418820c2),(166,p 0x657294926896294824418820c2),(500,p 0xb5ac318c)] ?_
  decide +kernel

theorem step44906 : Forces 13 101 9 [2,1,0,6,0,0,0,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44907 : Forces 13 101 9 [2,1,8,6,0,0,0,5,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step44908 : Forces 13 101 9 [2,1,0,6,8,0,0,5,0,7,0,4] [] Required := by
  refine priced 10000 [(370,p 0x64c5a8c9894134c831441882c518828c2),(371,p 0x64c5a8c9894134c831439882c518828c2),(370,p 0x64c5a8c94941344831439882c518828c2)] ?_
  decide +kernel

theorem step44909 : Forces 13 101 9 [2,1,0,6,0,8,0,5,0,7,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step44910 : Forces 13 101 9 [2,1,0,6,0,0,8,5,0,7,0,4] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8c98940a49c9a241482c518828c2),(513,p 0x3262d45494a089a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step44911 : Forces 13 101 9 [2,1,0,6,0,0,0,5,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step92573 : Forces 13 101 10 [2,1,0,6,0,0,0,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step92574 : Forces 13 101 10 [2,1,9,6,0,0,0,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92575 : Forces 13 101 10 [2,1,0,6,9,0,0,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155712 : Forces 13 101 11 [2,1,0,6,0,9,0,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155713 : Forces 13 101 11 [2,1,10,6,0,9,0,5,0,7,8,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step155714 : Forces 13 101 11 [2,1,0,6,10,9,0,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step155715 : Forces 13 101 11 [2,1,0,6,0,9,10,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155716 : Forces 13 101 11 [2,1,0,6,0,9,0,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92576 : Forces 13 101 10 [2,1,0,6,0,9,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step155712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155713⟩, True.intro⟩, step155714⟩, True.intro⟩, step155715⟩, True.intro⟩, step155716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155717 : Forces 13 101 11 [2,1,0,6,0,0,9,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155718 : Forces 13 101 11 [2,1,10,6,0,0,9,5,0,7,8,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step155719 : Forces 13 101 11 [2,1,0,6,10,0,9,5,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155720 : Forces 13 101 11 [2,1,0,6,0,10,9,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155721 : Forces 13 101 11 [2,1,0,6,0,0,9,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92577 : Forces 13 101 10 [2,1,0,6,0,0,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step155717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155718⟩, True.intro⟩, step155719⟩, step155720⟩, True.intro⟩, True.intro⟩, step155721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92578 : Forces 13 101 10 [2,1,0,6,0,0,0,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step44912 : Forces 13 101 9 [2,1,0,6,0,0,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step92573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92574⟩, True.intro⟩, step92575⟩, step92576⟩, step92577⟩, True.intro⟩, step92578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19910 : Forces 13 101 8 [2,1,0,6,0,0,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step44906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44907⟩, True.intro⟩, step44908⟩, step44909⟩, step44910⟩, True.intro⟩, step44911⟩, True.intro⟩, step44912⟩, True.intro⟩
  decide +kernel

theorem step44913 : Forces 13 101 9 [2,1,0,6,0,0,0,5,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44914 : Forces 13 101 9 [2,1,8,6,0,0,0,5,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44915 : Forces 13 101 9 [2,1,0,6,8,0,0,5,0,0,7,4] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step92579 : Forces 13 101 10 [2,1,0,6,0,8,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92580 : Forces 13 101 10 [2,1,9,6,0,8,0,5,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step92581 : Forces 13 101 10 [2,1,0,6,9,8,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155722 : Forces 13 101 11 [2,1,0,6,0,8,9,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155723 : Forces 13 101 11 [2,1,10,6,0,8,9,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155724 : Forces 13 101 11 [2,1,0,6,10,8,9,5,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step155725 : Forces 13 101 11 [2,1,0,6,0,8,9,5,10,0,7,4] [] Required := by
  refine priced 10000 [(758,p 0x64c524629029472239482c518828c2),(151,p 0x3262922d482239482c518828c2),(303,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step155726 : Forces 13 101 11 [2,1,0,6,0,8,9,5,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step92582 : Forces 13 101 10 [2,1,0,6,0,8,9,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step155722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155723⟩, True.intro⟩, step155724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155725⟩, step155726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92583 : Forces 13 101 10 [2,1,0,6,0,8,0,5,9,0,7,4] [] Required := by
  refine priced 10002 [(167,p 0x19314918a41524e622394834618830c2),(666,p 0x19314918a41524e62239482c518828c2),(167,p 0x192d4914a41320e61a314824418820c2),(167,p 0xc94a49320e61a294824418820c2)] ?_
  decide +kernel

theorem step155727 : Forces 13 101 11 [2,1,0,6,0,8,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155728 : Forces 13 101 11 [2,1,10,6,0,8,0,5,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155729 : Forces 13 101 11 [2,1,0,6,10,8,0,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step333068 : Forces 13 101 13 [2,1,0,6,0,8,10,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333069 : Forces 13 101 13 [2,1,12,6,0,8,10,5,0,9,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333070 : Forces 13 101 13 [2,1,0,6,12,8,10,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step333071 : Forces 13 101 13 [2,1,0,6,0,8,10,5,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237652 : Forces 13 101 12 [2,1,0,6,0,8,10,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step333068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333069⟩, True.intro⟩, step333070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155730 : Forces 13 101 11 [2,1,0,6,0,8,10,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237652
  decide +kernel

theorem step155731 : Forces 13 101 11 [2,1,0,6,0,8,0,5,10,9,7,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step92584 : Forces 13 101 10 [2,1,0,6,0,8,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step155727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155728⟩, True.intro⟩, step155729⟩, True.intro⟩, step155730⟩, True.intro⟩, step155731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44916 : Forces 13 101 9 [2,1,0,6,0,8,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step92579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92580⟩, True.intro⟩, step92581⟩, True.intro⟩, step92582⟩, True.intro⟩, step92583⟩, step92584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92585 : Forces 13 101 10 [2,1,0,6,0,0,8,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92586 : Forces 13 101 10 [2,1,9,6,0,0,8,5,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step92587 : Forces 13 101 10 [2,1,0,6,9,0,8,5,0,0,7,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step155732 : Forces 13 101 11 [2,1,0,6,0,9,8,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155733 : Forces 13 101 11 [2,1,10,6,0,9,8,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155734 : Forces 13 101 11 [2,1,0,6,10,9,8,5,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step155735 : Forces 13 101 11 [2,1,0,6,0,9,8,5,10,0,7,4] [] Required := by
  refine priced 10000 [(152,p 0x64c52462902d472239482c518828c2),(757,p 0x64c5245a9029472239482c518828c2),(303,p 0x192d491a294824418820c2)] ?_
  decide +kernel

theorem step155736 : Forces 13 101 11 [2,1,0,6,0,9,8,5,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step92588 : Forces 13 101 10 [2,1,0,6,0,9,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step155732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155733⟩, True.intro⟩, step155734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155735⟩, step155736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92589 : Forces 13 101 10 [2,1,0,6,0,0,8,5,9,0,7,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc98a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step155737 : Forces 13 101 11 [2,1,0,6,0,0,8,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155738 : Forces 13 101 11 [2,1,10,6,0,0,8,5,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155739 : Forces 13 101 11 [2,1,0,6,10,0,8,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step333072 : Forces 13 101 13 [2,1,0,6,0,10,8,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333073 : Forces 13 101 13 [2,1,12,6,0,10,8,5,0,9,7,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step333074 : Forces 13 101 13 [2,1,0,6,12,10,8,5,0,9,7,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step333075 : Forces 13 101 13 [2,1,0,6,0,10,8,5,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237653 : Forces 13 101 12 [2,1,0,6,0,10,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step333072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333073⟩, True.intro⟩, step333074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155740 : Forces 13 101 11 [2,1,0,6,0,10,8,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237653
  decide +kernel

theorem step155741 : Forces 13 101 11 [2,1,0,6,0,0,8,5,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step92590 : Forces 13 101 10 [2,1,0,6,0,0,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step155737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155738⟩, True.intro⟩, step155739⟩, step155740⟩, True.intro⟩, True.intro⟩, step155741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44917 : Forces 13 101 9 [2,1,0,6,0,0,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step92585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92586⟩, True.intro⟩, step92587⟩, step92588⟩, True.intro⟩, True.intro⟩, step92589⟩, step92590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44918 : Forces 13 101 9 [2,1,0,6,0,0,0,5,8,0,7,4] [] Required := by
  refine priced 10000 [(256,p 0x32629231482a9a2394834618830c2),(513,p 0x32629231482a9a239482c518828c2),(385,p 0x325a9229482699a314824418820c2)] ?_
  decide +kernel

theorem step92591 : Forces 13 101 10 [2,1,0,6,0,0,0,5,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step92592 : Forces 13 101 10 [2,1,9,6,0,0,0,5,0,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step92593 : Forces 13 101 10 [2,1,0,6,9,0,0,5,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155742 : Forces 13 101 11 [2,1,0,6,0,9,0,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155743 : Forces 13 101 11 [2,1,10,6,0,9,0,5,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155744 : Forces 13 101 11 [2,1,0,6,10,9,0,5,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step155745 : Forces 13 101 11 [2,1,0,6,0,9,10,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155746 : Forces 13 101 11 [2,1,0,6,0,9,0,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92594 : Forces 13 101 10 [2,1,0,6,0,9,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step155742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155743⟩, True.intro⟩, step155744⟩, True.intro⟩, step155745⟩, True.intro⟩, step155746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155747 : Forces 13 101 11 [2,1,0,6,0,0,9,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155748 : Forces 13 101 11 [2,1,10,6,0,0,9,5,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333076 : Forces 13 101 13 [2,1,0,6,10,0,9,5,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333077 : Forces 13 101 13 [2,1,12,6,10,0,9,5,0,8,7,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step395890 : Forces 13 101 14 [2,1,0,6,10,12,9,5,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395891 : Forces 13 101 14 [2,1,13,6,10,12,9,5,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395892 : Forces 13 101 14 [2,1,0,6,10,12,9,5,13,8,7,4] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step333078 : Forces 13 101 13 [2,1,0,6,10,12,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step395890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333079 : Forces 13 101 13 [2,1,0,6,10,0,9,5,12,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237654 : Forces 13 101 12 [2,1,0,6,10,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step333076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333077⟩, True.intro⟩, True.intro⟩, step333078⟩, True.intro⟩, True.intro⟩, step333079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155749 : Forces 13 101 11 [2,1,0,6,10,0,9,5,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step237654
  decide +kernel

theorem step155750 : Forces 13 101 11 [2,1,0,6,0,10,9,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155751 : Forces 13 101 11 [2,1,0,6,0,0,9,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92595 : Forces 13 101 10 [2,1,0,6,0,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step155747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155748⟩, True.intro⟩, step155749⟩, step155750⟩, True.intro⟩, True.intro⟩, step155751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92596 : Forces 13 101 10 [2,1,0,6,0,0,0,5,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step44919 : Forces 13 101 9 [2,1,0,6,0,0,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step92591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92592⟩, True.intro⟩, step92593⟩, step92594⟩, step92595⟩, True.intro⟩, step92596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19911 : Forces 13 101 8 [2,1,0,6,0,0,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step44913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44914⟩, True.intro⟩, step44915⟩, step44916⟩, step44917⟩, True.intro⟩, step44918⟩, step44919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9013 : Forces 13 101 7 [2,1,0,6,0,0,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step19904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19905⟩, True.intro⟩, step19906⟩, step19907⟩, step19908⟩, True.intro⟩, step19909⟩, step19910⟩, step19911⟩, True.intro⟩
  decide +kernel

end Pure13L101
