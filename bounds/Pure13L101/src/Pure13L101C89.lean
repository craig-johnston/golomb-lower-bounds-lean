import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23103 : Forces 13 101 9 [1,2,0,5,0,7,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23104 : Forces 13 101 9 [1,2,8,5,0,7,0,6,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step23105 : Forces 13 101 9 [1,2,0,5,8,7,0,6,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step51552 : Forces 13 101 10 [1,2,0,5,0,7,8,6,0,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step51553 : Forces 13 101 10 [1,2,9,5,0,7,8,6,0,0,0,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step51554 : Forces 13 101 10 [1,2,0,5,9,7,8,6,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step51555 : Forces 13 101 10 [1,2,0,5,0,7,8,6,9,0,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step51556 : Forces 13 101 10 [1,2,0,5,0,7,8,6,0,9,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464b4a0524e25262241482c518828c2),(476,p 0x19316a2e525025271e314824418820c2),(477,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step102524 : Forces 13 101 11 [1,2,0,5,0,7,8,6,0,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102525 : Forces 13 101 11 [1,2,10,5,0,7,8,6,0,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102526 : Forces 13 101 11 [1,2,0,5,10,7,8,6,0,0,9,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step102527 : Forces 13 101 11 [1,2,0,5,0,7,8,6,10,0,9,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step168510 : Forces 13 101 12 [1,2,0,5,0,7,8,6,0,10,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168511 : Forces 13 101 12 [1,2,11,5,0,7,8,6,0,10,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168512 : Forces 13 101 12 [1,2,0,5,11,7,8,6,0,10,9,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step168513 : Forces 13 101 12 [1,2,0,5,0,7,8,6,11,10,9,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step102528 : Forces 13 101 11 [1,2,0,5,0,7,8,6,0,10,9,4] [] Required := by
  refine splitGap ?_ step168510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168511⟩, True.intro⟩, step168512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51557 : Forces 13 101 10 [1,2,0,5,0,7,8,6,0,0,9,4] [] Required := by
  refine splitGap ?_ step102524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102525⟩, True.intro⟩, step102526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102527⟩, step102528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23106 : Forces 13 101 9 [1,2,0,5,0,7,8,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step51552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51553⟩, True.intro⟩, step51554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51555⟩, step51556⟩, step51557⟩, True.intro⟩
  decide +kernel

theorem step23107 : Forces 13 101 9 [1,2,0,5,0,7,0,6,8,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step51558 : Forces 13 101 10 [1,2,0,5,0,7,0,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51559 : Forces 13 101 10 [1,2,9,5,0,7,0,6,0,8,0,4] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0a92731118a40c51852882942),(222,p 0x3262d464c4a0992731118a40c51852882942),(126,p 0x3262d464b4a0990731118a40a51852882942),(159,p 0x3262d45ca4a0990731114a40a51852882942),(601,p 0x19316a264a50448398314a),(32,p 0x64c5a8992940839c294a),(31,p 0x316b12948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step51560 : Forces 13 101 10 [1,2,0,5,9,7,0,6,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step51561 : Forces 13 101 10 [1,2,0,5,0,7,9,6,0,8,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step51562 : Forces 13 101 10 [1,2,0,5,0,7,0,6,9,8,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step102529 : Forces 13 101 11 [1,2,0,5,0,7,0,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102530 : Forces 13 101 11 [1,2,10,5,0,7,0,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102531 : Forces 13 101 11 [1,2,0,5,10,7,0,6,0,8,9,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step102532 : Forces 13 101 11 [1,2,0,5,0,7,10,6,0,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102533 : Forces 13 101 11 [1,2,0,5,0,7,0,6,10,8,9,4] [] Required := by
  refine priced 10000 [(208,p 0x1524e622394834618830c2),(417,p 0x1524e62239482c518828c2),(625,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51563 : Forces 13 101 10 [1,2,0,5,0,7,0,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step102529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102530⟩, True.intro⟩, step102531⟩, True.intro⟩, step102532⟩, True.intro⟩, step102533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23108 : Forces 13 101 9 [1,2,0,5,0,7,0,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step51558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51559⟩, True.intro⟩, step51560⟩, True.intro⟩, step51561⟩, True.intro⟩, step51562⟩, True.intro⟩, step51563⟩, True.intro⟩
  decide +kernel

theorem step51564 : Forces 13 101 10 [1,2,0,5,0,7,0,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51565 : Forces 13 101 10 [1,2,9,5,0,7,0,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51566 : Forces 13 101 10 [1,2,0,5,9,7,0,6,0,0,8,4] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step102534 : Forces 13 101 11 [1,2,0,5,0,7,9,6,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102535 : Forces 13 101 11 [1,2,10,5,0,7,9,6,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102536 : Forces 13 101 11 [1,2,0,5,10,7,9,6,0,0,8,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102537 : Forces 13 101 11 [1,2,0,5,0,7,9,6,10,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step102538 : Forces 13 101 11 [1,2,0,5,0,7,9,6,0,10,8,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step51567 : Forces 13 101 10 [1,2,0,5,0,7,9,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step102534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102535⟩, True.intro⟩, step102536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102537⟩, step102538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102539 : Forces 13 101 11 [1,2,0,5,0,7,0,6,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102540 : Forces 13 101 11 [1,2,10,5,0,7,0,6,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102541 : Forces 13 101 11 [1,2,0,5,10,7,0,6,9,0,8,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step102542 : Forces 13 101 11 [1,2,0,5,0,7,10,6,9,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step102543 : Forces 13 101 11 [1,2,0,5,0,7,0,6,9,10,8,4] [] Required := by
  refine priced 10000 [(208,p 0x1524e622394834618830c2),(417,p 0x1524e62239482c518828c2),(625,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51568 : Forces 13 101 10 [1,2,0,5,0,7,0,6,9,0,8,4] [] Required := by
  refine splitGap ?_ step102539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102540⟩, True.intro⟩, step102541⟩, True.intro⟩, step102542⟩, True.intro⟩, True.intro⟩, step102543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102544 : Forces 13 101 11 [1,2,0,5,0,7,0,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102545 : Forces 13 101 11 [1,2,10,5,0,7,0,6,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102546 : Forces 13 101 11 [1,2,0,5,10,7,0,6,0,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step102547 : Forces 13 101 11 [1,2,0,5,0,7,10,6,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102548 : Forces 13 101 11 [1,2,0,5,0,7,0,6,10,9,8,4] [] Required := by
  refine priced 10000 [(208,p 0x1524e622394834618830c2),(417,p 0x1524e62239482c518828c2),(625,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51569 : Forces 13 101 10 [1,2,0,5,0,7,0,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step102544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102545⟩, True.intro⟩, step102546⟩, True.intro⟩, step102547⟩, True.intro⟩, step102548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23109 : Forces 13 101 9 [1,2,0,5,0,7,0,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step51564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51565⟩, True.intro⟩, step51566⟩, True.intro⟩, step51567⟩, True.intro⟩, step51568⟩, step51569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10696 : Forces 13 101 8 [1,2,0,5,0,7,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23104⟩, True.intro⟩, step23105⟩, True.intro⟩, step23106⟩, True.intro⟩, step23107⟩, step23108⟩, step23109⟩, True.intro⟩
  decide +kernel

theorem step23110 : Forces 13 101 9 [1,2,0,5,0,0,7,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step23111 : Forces 13 101 9 [1,2,8,5,0,0,7,6,0,0,0,4] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step23112 : Forces 13 101 9 [1,2,0,5,8,0,7,6,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step23113 : Forces 13 101 9 [1,2,0,5,0,8,7,6,0,0,0,4] [] Required := by
  refine priced 10002 [(159,p 0x65964c4a05a4e29262241482c518828c2),(317,p 0x65964b4a0524e25262241482c518828c2),(953,p 0x32caa525025271e314824418820c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step23114 : Forces 13 101 9 [1,2,0,5,0,0,7,6,8,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step51570 : Forces 13 101 10 [1,2,0,5,0,0,7,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51571 : Forces 13 101 10 [1,2,9,5,0,0,7,6,0,8,0,4] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0524e4d118a40c51852882942),(222,p 0x3262d464c4a04a4e4d118a40c51852882942),(126,p 0x3262d464b4a04a4e45118a40a51852882942),(159,p 0x3262d45ca4a04a4e45114a40a51852882942),(601,p 0xc98b513252822314a),(32,p 0xc98b51325281a294a),(31,p 0x62d625291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step51572 : Forces 13 101 10 [1,2,0,5,9,0,7,6,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step51573 : Forces 13 101 10 [1,2,0,5,0,9,7,6,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464b4a0524e25262241482c518828c2),(476,p 0x19316a2e525025271e314824418820c2),(477,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step51574 : Forces 13 101 10 [1,2,0,5,0,0,7,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step51575 : Forces 13 101 10 [1,2,0,5,0,0,7,6,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23115 : Forces 13 101 9 [1,2,0,5,0,0,7,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step51570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51571⟩, True.intro⟩, step51572⟩, step51573⟩, True.intro⟩, True.intro⟩, step51574⟩, True.intro⟩, step51575⟩, True.intro⟩
  decide +kernel

theorem step51576 : Forces 13 101 10 [1,2,0,5,0,0,7,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51577 : Forces 13 101 10 [1,2,9,5,0,0,7,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51578 : Forces 13 101 10 [1,2,0,5,9,0,7,6,0,0,8,4] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step102549 : Forces 13 101 11 [1,2,0,5,0,9,7,6,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102550 : Forces 13 101 11 [1,2,10,5,0,9,7,6,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102551 : Forces 13 101 11 [1,2,0,5,10,9,7,6,0,0,8,4] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step102552 : Forces 13 101 11 [1,2,0,5,0,9,7,6,10,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step102553 : Forces 13 101 11 [1,2,0,5,0,9,7,6,0,10,8,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step51579 : Forces 13 101 10 [1,2,0,5,0,9,7,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step102549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102550⟩, True.intro⟩, step102551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102552⟩, step102553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51580 : Forces 13 101 10 [1,2,0,5,0,0,7,6,9,0,8,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(105,p 0x19314916a40a51c99e314824418820c2),(212,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step102554 : Forces 13 101 11 [1,2,0,5,0,0,7,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102555 : Forces 13 101 11 [1,2,10,5,0,0,7,6,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102556 : Forces 13 101 11 [1,2,0,5,10,0,7,6,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step102557 : Forces 13 101 11 [1,2,0,5,0,10,7,6,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102558 : Forces 13 101 11 [1,2,0,5,0,0,7,6,10,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step51581 : Forces 13 101 10 [1,2,0,5,0,0,7,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step102554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102555⟩, True.intro⟩, step102556⟩, step102557⟩, True.intro⟩, True.intro⟩, step102558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23116 : Forces 13 101 9 [1,2,0,5,0,0,7,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step51576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51577⟩, True.intro⟩, step51578⟩, step51579⟩, True.intro⟩, True.intro⟩, step51580⟩, step51581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10697 : Forces 13 101 8 [1,2,0,5,0,0,7,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23111⟩, True.intro⟩, step23112⟩, step23113⟩, True.intro⟩, True.intro⟩, step23114⟩, step23115⟩, step23116⟩, True.intro⟩
  decide +kernel

theorem step10698 : Forces 13 101 8 [1,2,0,5,0,0,0,6,7,0,0,4] [] Required := by
  refine priced 10005 [(219,p 0xcb2629231482a9a2394834618830c2),(601,p 0xcb2629231482a9a239482c518828c2),(164,p 0xcb262922d482699a314824418820c2),(164,p 0x65729492689a294824418820c2),(327,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23117 : Forces 13 101 9 [1,2,0,5,0,0,0,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step23118 : Forces 13 101 9 [1,2,8,5,0,0,0,6,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step23119 : Forces 13 101 9 [1,2,0,5,8,0,0,6,0,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step51582 : Forces 13 101 10 [1,2,0,5,0,8,0,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51583 : Forces 13 101 10 [1,2,9,5,0,8,0,6,0,7,0,4] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0a92731118a40c51852882942),(222,p 0x3262d464c4a0992731118a40c51852882942),(126,p 0x3262d464b4a0990731118a40a51852882942),(159,p 0x3262d45ca4a0990731114a40a51852882942),(601,p 0x19316a264a50448398314a),(32,p 0x64c5a8992940839c294a),(31,p 0x316b12948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step51584 : Forces 13 101 10 [1,2,0,5,9,8,0,6,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step102559 : Forces 13 101 11 [1,2,0,5,0,8,9,6,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102560 : Forces 13 101 11 [1,2,10,5,0,8,9,6,0,7,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step102561 : Forces 13 101 11 [1,2,0,5,10,8,9,6,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102562 : Forces 13 101 11 [1,2,0,5,0,8,9,6,10,7,0,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102563 : Forces 13 101 11 [1,2,0,5,0,8,9,6,0,7,10,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step51585 : Forces 13 101 10 [1,2,0,5,0,8,9,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step102559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102560⟩, True.intro⟩, step102561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102562⟩, True.intro⟩, step102563⟩, True.intro⟩
  decide +kernel

theorem step51586 : Forces 13 101 10 [1,2,0,5,0,8,0,6,9,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step102564 : Forces 13 101 11 [1,2,0,5,0,8,0,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102565 : Forces 13 101 11 [1,2,10,5,0,8,0,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102566 : Forces 13 101 11 [1,2,0,5,10,8,0,6,0,7,9,4] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step102567 : Forces 13 101 11 [1,2,0,5,0,8,10,6,0,7,9,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step102568 : Forces 13 101 11 [1,2,0,5,0,8,0,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step51587 : Forces 13 101 10 [1,2,0,5,0,8,0,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step102564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102565⟩, True.intro⟩, step102566⟩, True.intro⟩, step102567⟩, True.intro⟩, step102568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23120 : Forces 13 101 9 [1,2,0,5,0,8,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step51582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51583⟩, True.intro⟩, step51584⟩, True.intro⟩, step51585⟩, True.intro⟩, step51586⟩, True.intro⟩, step51587⟩, True.intro⟩
  decide +kernel

theorem step51588 : Forces 13 101 10 [1,2,0,5,0,0,8,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51589 : Forces 13 101 10 [1,2,9,5,0,0,8,6,0,7,0,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step51590 : Forces 13 101 10 [1,2,0,5,9,0,8,6,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step102569 : Forces 13 101 11 [1,2,0,5,0,9,8,6,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102570 : Forces 13 101 11 [1,2,10,5,0,9,8,6,0,7,0,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step102571 : Forces 13 101 11 [1,2,0,5,10,9,8,6,0,7,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step102572 : Forces 13 101 11 [1,2,0,5,0,9,8,6,10,7,0,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102573 : Forces 13 101 11 [1,2,0,5,0,9,8,6,0,7,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step51591 : Forces 13 101 10 [1,2,0,5,0,9,8,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step102569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102570⟩, True.intro⟩, step102571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102572⟩, True.intro⟩, step102573⟩, True.intro⟩
  decide +kernel

theorem step51592 : Forces 13 101 10 [1,2,0,5,0,0,8,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step102574 : Forces 13 101 11 [1,2,0,5,0,0,8,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102575 : Forces 13 101 11 [1,2,10,5,0,0,8,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102576 : Forces 13 101 11 [1,2,0,5,10,0,8,6,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step168514 : Forces 13 101 12 [1,2,0,5,0,10,8,6,0,7,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168515 : Forces 13 101 12 [1,2,11,5,0,10,8,6,0,7,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168516 : Forces 13 101 12 [1,2,0,5,11,10,8,6,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step168517 : Forces 13 101 12 [1,2,0,5,0,10,8,6,11,7,9,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step102577 : Forces 13 101 11 [1,2,0,5,0,10,8,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step168514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168515⟩, True.intro⟩, step168516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102578 : Forces 13 101 11 [1,2,0,5,0,0,8,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step51593 : Forces 13 101 10 [1,2,0,5,0,0,8,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step102574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102575⟩, True.intro⟩, step102576⟩, step102577⟩, True.intro⟩, True.intro⟩, step102578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23121 : Forces 13 101 9 [1,2,0,5,0,0,8,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step51588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51589⟩, True.intro⟩, step51590⟩, step51591⟩, True.intro⟩, True.intro⟩, step51592⟩, True.intro⟩, step51593⟩, True.intro⟩
  decide +kernel

theorem step23122 : Forces 13 101 9 [1,2,0,5,0,0,0,6,8,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step51594 : Forces 13 101 10 [1,2,0,5,0,0,0,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51595 : Forces 13 101 10 [1,2,9,5,0,0,0,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51596 : Forces 13 101 10 [1,2,0,5,9,0,0,6,0,7,8,4] [] Required := by
  refine priced 9998 [(290,p 0xc9894154c8314418834618830c2),(435,p 0xc98941544831441882c518828c2),(145,p 0xc98941544831439882c518828c2),(144,p 0xc94941344831439882c518828c2)] ?_
  decide +kernel

theorem step102579 : Forces 13 101 11 [1,2,0,5,0,9,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102580 : Forces 13 101 11 [1,2,10,5,0,9,0,6,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102581 : Forces 13 101 11 [1,2,0,5,10,9,0,6,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step102582 : Forces 13 101 11 [1,2,0,5,0,9,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step102583 : Forces 13 101 11 [1,2,0,5,0,9,0,6,10,7,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51597 : Forces 13 101 10 [1,2,0,5,0,9,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step102579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102580⟩, True.intro⟩, step102581⟩, True.intro⟩, step102582⟩, True.intro⟩, step102583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51598 : Forces 13 101 10 [1,2,0,5,0,0,9,6,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step51599 : Forces 13 101 10 [1,2,0,5,0,0,0,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23123 : Forces 13 101 9 [1,2,0,5,0,0,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step51594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51595⟩, True.intro⟩, step51596⟩, step51597⟩, step51598⟩, True.intro⟩, step51599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10699 : Forces 13 101 8 [1,2,0,5,0,0,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step23117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23118⟩, True.intro⟩, step23119⟩, step23120⟩, step23121⟩, True.intro⟩, step23122⟩, True.intro⟩, step23123⟩, True.intro⟩
  decide +kernel

end Pure13L101
