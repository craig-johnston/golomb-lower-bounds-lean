import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23586 : Forces 13 101 9 [1,2,0,0,0,5,7,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step23587 : Forces 13 101 9 [1,2,8,0,0,5,7,0,0,6,0,4] [] Required := by
  refine priced 10001 [(275,p 0x64c5a8cae520e29062278e41862083102),(92,p 0x64c5a8caa4a0e21061e68841842082102),(321,p 0x64c5a8caa4a0e21061e58841842082102),(92,p 0x64c5a8ca64a0e21061e58841842082102),(504,p 0x64c5a8aa6420e21061e58841842082102),(1010,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step52680 : Forces 13 101 10 [1,2,0,8,0,5,7,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52681 : Forces 13 101 10 [1,2,9,8,0,5,7,0,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52682 : Forces 13 101 10 [1,2,0,8,9,5,7,0,0,6,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step103699 : Forces 13 101 11 [1,2,0,8,0,5,7,9,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103700 : Forces 13 101 11 [1,2,10,8,0,5,7,9,0,6,0,4] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step103701 : Forces 13 101 11 [1,2,0,8,10,5,7,9,0,6,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c98940a49c4a4c34618830c2),(334,p 0x64c5a8c98940949c4a4c2c518828c2),(333,p 0x64c5a8c96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step103702 : Forces 13 101 11 [1,2,0,8,0,5,7,9,10,6,0,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step103703 : Forces 13 101 11 [1,2,0,8,0,5,7,9,0,6,10,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step52683 : Forces 13 101 10 [1,2,0,8,0,5,7,9,0,6,0,4] [] Required := by
  refine splitGap ?_ step103699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103700⟩, True.intro⟩, step103701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103702⟩, True.intro⟩, step103703⟩, True.intro⟩
  decide +kernel

theorem step52684 : Forces 13 101 10 [1,2,0,8,0,5,7,0,9,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103704 : Forces 13 101 11 [1,2,0,8,0,5,7,0,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103705 : Forces 13 101 11 [1,2,10,8,0,5,7,0,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103706 : Forces 13 101 11 [1,2,0,8,10,5,7,0,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step169309 : Forces 13 101 12 [1,2,0,8,0,5,7,10,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169310 : Forces 13 101 12 [1,2,11,8,0,5,7,10,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169311 : Forces 13 101 12 [1,2,0,8,11,5,7,10,0,6,9,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step169312 : Forces 13 101 12 [1,2,0,8,0,5,7,10,11,6,9,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step103707 : Forces 13 101 11 [1,2,0,8,0,5,7,10,0,6,9,4] [] Required := by
  refine splitGap ?_ step169309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169310⟩, True.intro⟩, step169311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103708 : Forces 13 101 11 [1,2,0,8,0,5,7,0,10,6,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52685 : Forces 13 101 10 [1,2,0,8,0,5,7,0,0,6,9,4] [] Required := by
  refine splitGap ?_ step103704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103705⟩, True.intro⟩, step103706⟩, True.intro⟩, True.intro⟩, step103707⟩, step103708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23588 : Forces 13 101 9 [1,2,0,8,0,5,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step52680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52681⟩, True.intro⟩, step52682⟩, True.intro⟩, True.intro⟩, step52683⟩, step52684⟩, True.intro⟩, step52685⟩, True.intro⟩
  decide +kernel

theorem step23589 : Forces 13 101 9 [1,2,0,0,8,5,7,0,0,6,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52686 : Forces 13 101 10 [1,2,0,0,0,5,7,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step52687 : Forces 13 101 10 [1,2,9,0,0,5,7,8,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step103709 : Forces 13 101 11 [1,2,0,9,0,5,7,8,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103710 : Forces 13 101 11 [1,2,10,9,0,5,7,8,0,6,0,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step103711 : Forces 13 101 11 [1,2,0,9,10,5,7,8,0,6,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103712 : Forces 13 101 11 [1,2,0,9,0,5,7,8,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step103713 : Forces 13 101 11 [1,2,0,9,0,5,7,8,0,6,10,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step52688 : Forces 13 101 10 [1,2,0,9,0,5,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step103709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103710⟩, True.intro⟩, step103711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103712⟩, True.intro⟩, step103713⟩, True.intro⟩
  decide +kernel

theorem step52689 : Forces 13 101 10 [1,2,0,0,9,5,7,8,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52690 : Forces 13 101 10 [1,2,0,0,0,5,7,8,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step52691 : Forces 13 101 10 [1,2,0,0,0,5,7,8,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23590 : Forces 13 101 9 [1,2,0,0,0,5,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step52686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52687⟩, step52688⟩, step52689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52690⟩, True.intro⟩, step52691⟩, True.intro⟩
  decide +kernel

theorem step52692 : Forces 13 101 10 [1,2,0,0,0,5,7,0,8,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52693 : Forces 13 101 10 [1,2,9,0,0,5,7,0,8,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52694 : Forces 13 101 10 [1,2,0,9,0,5,7,0,8,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52695 : Forces 13 101 10 [1,2,0,0,9,5,7,0,8,6,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step52696 : Forces 13 101 10 [1,2,0,0,0,5,7,9,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step52697 : Forces 13 101 10 [1,2,0,0,0,5,7,0,8,6,9,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23591 : Forces 13 101 9 [1,2,0,0,0,5,7,0,8,6,0,4] [] Required := by
  refine splitGap ?_ step52692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52693⟩, step52694⟩, step52695⟩, True.intro⟩, True.intro⟩, step52696⟩, True.intro⟩, True.intro⟩, step52697⟩, True.intro⟩
  decide +kernel

theorem step23592 : Forces 13 101 9 [1,2,0,0,0,5,7,0,0,6,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10817 : Forces 13 101 8 [1,2,0,0,0,5,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23587⟩, step23588⟩, step23589⟩, True.intro⟩, True.intro⟩, step23590⟩, step23591⟩, True.intro⟩, step23592⟩, True.intro⟩
  decide +kernel

theorem step23593 : Forces 13 101 9 [1,2,0,0,0,5,0,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52698 : Forces 13 101 10 [1,2,8,0,0,5,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step52699 : Forces 13 101 10 [1,2,8,9,0,5,0,7,0,6,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step52700 : Forces 13 101 10 [1,2,8,0,9,5,0,7,0,6,0,4] [] Required := by
  refine priced 10003 [(741,p 0x3262d464c4a0a94730839478c41862083102),(370,p 0x19316a2a4a504473982108),(741,p 0xb5ac39ce),(1852,p 0x5ad6)] ?_
  decide +kernel

theorem step52701 : Forces 13 101 10 [1,2,8,0,0,5,9,7,0,6,0,4] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step52702 : Forces 13 101 10 [1,2,8,0,0,5,0,7,9,6,0,4] [] Required := by
  refine priced 9999 [(339,p 0x3262d4316918b41524e62268c41862083102),(847,p 0x19316a18b49320e61e68841842082102),(339,p 0xc96b51120e61a2108),(170,p 0x325ad41ce71a2108),(339,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step52703 : Forces 13 101 10 [1,2,8,0,0,5,0,7,0,6,9,4] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61a58841842082102),(1,p 0x12948739c314a)] ?_
  decide +kernel

theorem step23594 : Forces 13 101 9 [1,2,8,0,0,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step52698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52699⟩, step52700⟩, True.intro⟩, step52701⟩, True.intro⟩, step52702⟩, True.intro⟩, step52703⟩, True.intro⟩
  decide +kernel

theorem step52704 : Forces 13 101 10 [1,2,0,8,0,5,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52705 : Forces 13 101 10 [1,2,9,8,0,5,0,7,0,6,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step52706 : Forces 13 101 10 [1,2,0,8,9,5,0,7,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step103714 : Forces 13 101 11 [1,2,0,8,0,5,9,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103715 : Forces 13 101 11 [1,2,10,8,0,5,9,7,0,6,0,4] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step103716 : Forces 13 101 11 [1,2,0,8,10,5,9,7,0,6,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c98940a49c4a4c34618830c2),(334,p 0x64c5a8c98940949c4a4c2c518828c2),(333,p 0x64c5a8c96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step103717 : Forces 13 101 11 [1,2,0,8,0,5,9,7,10,6,0,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step103718 : Forces 13 101 11 [1,2,0,8,0,5,9,7,0,6,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step52707 : Forces 13 101 10 [1,2,0,8,0,5,9,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step103714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103715⟩, True.intro⟩, step103716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103717⟩, True.intro⟩, step103718⟩, True.intro⟩
  decide +kernel

theorem step52708 : Forces 13 101 10 [1,2,0,8,0,5,0,7,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step103719 : Forces 13 101 11 [1,2,0,8,0,5,0,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103720 : Forces 13 101 11 [1,2,10,8,0,5,0,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103721 : Forces 13 101 11 [1,2,0,8,10,5,0,7,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103722 : Forces 13 101 11 [1,2,0,8,0,5,10,7,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103723 : Forces 13 101 11 [1,2,0,8,0,5,0,7,10,6,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52709 : Forces 13 101 10 [1,2,0,8,0,5,0,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step103719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103720⟩, True.intro⟩, step103721⟩, True.intro⟩, step103722⟩, True.intro⟩, step103723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23595 : Forces 13 101 9 [1,2,0,8,0,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step52704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52705⟩, True.intro⟩, step52706⟩, True.intro⟩, step52707⟩, True.intro⟩, step52708⟩, True.intro⟩, step52709⟩, True.intro⟩
  decide +kernel

theorem step52710 : Forces 13 101 10 [1,2,0,0,8,5,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103724 : Forces 13 101 11 [1,2,9,0,8,5,0,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step103725 : Forces 13 101 11 [1,2,9,10,8,5,0,7,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step103726 : Forces 13 101 11 [1,2,9,0,8,5,10,7,0,6,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step103727 : Forces 13 101 11 [1,2,9,0,8,5,0,7,10,6,0,4] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a92730839468c41862083102),(2,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step103728 : Forces 13 101 11 [1,2,9,0,8,5,0,7,0,6,10,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step52711 : Forces 13 101 10 [1,2,9,0,8,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step103724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103725⟩, True.intro⟩, True.intro⟩, step103726⟩, True.intro⟩, step103727⟩, True.intro⟩, step103728⟩, True.intro⟩
  decide +kernel

theorem step52712 : Forces 13 101 10 [1,2,0,9,8,5,0,7,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52713 : Forces 13 101 10 [1,2,0,0,8,5,9,7,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52714 : Forces 13 101 10 [1,2,0,0,8,5,0,7,9,6,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step52715 : Forces 13 101 10 [1,2,0,0,8,5,0,7,0,6,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23596 : Forces 13 101 9 [1,2,0,0,8,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step52710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52711⟩, step52712⟩, True.intro⟩, True.intro⟩, step52713⟩, True.intro⟩, step52714⟩, True.intro⟩, step52715⟩, True.intro⟩
  decide +kernel

theorem step52716 : Forces 13 101 10 [1,2,0,0,0,5,8,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step52717 : Forces 13 101 10 [1,2,9,0,0,5,8,7,0,6,0,4] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step103729 : Forces 13 101 11 [1,2,0,9,0,5,8,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103730 : Forces 13 101 11 [1,2,10,9,0,5,8,7,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103731 : Forces 13 101 11 [1,2,0,9,10,5,8,7,0,6,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103732 : Forces 13 101 11 [1,2,0,9,0,5,8,7,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step103733 : Forces 13 101 11 [1,2,0,9,0,5,8,7,0,6,10,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step52718 : Forces 13 101 10 [1,2,0,9,0,5,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step103729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103730⟩, True.intro⟩, step103731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103732⟩, True.intro⟩, step103733⟩, True.intro⟩
  decide +kernel

theorem step52719 : Forces 13 101 10 [1,2,0,0,9,5,8,7,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52720 : Forces 13 101 10 [1,2,0,0,0,5,8,7,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step52721 : Forces 13 101 10 [1,2,0,0,0,5,8,7,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23597 : Forces 13 101 9 [1,2,0,0,0,5,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step52716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52717⟩, step52718⟩, step52719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52720⟩, True.intro⟩, step52721⟩, True.intro⟩
  decide +kernel

theorem step23598 : Forces 13 101 9 [1,2,0,0,0,5,0,7,8,6,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step52722 : Forces 13 101 10 [1,2,0,0,0,5,0,7,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52723 : Forces 13 101 10 [1,2,9,0,0,5,0,7,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step103734 : Forces 13 101 11 [1,2,0,9,0,5,0,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103735 : Forces 13 101 11 [1,2,10,9,0,5,0,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169313 : Forces 13 101 12 [1,2,0,9,10,5,0,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step169314 : Forces 13 101 12 [1,2,11,9,10,5,0,7,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169315 : Forces 13 101 12 [1,2,0,9,10,5,11,7,0,6,8,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step169316 : Forces 13 101 12 [1,2,0,9,10,5,0,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step103736 : Forces 13 101 11 [1,2,0,9,10,5,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step169313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169315⟩, True.intro⟩, step169316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169317 : Forces 13 101 12 [1,2,0,9,0,5,10,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169318 : Forces 13 101 12 [1,2,11,9,0,5,10,7,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350446 : Forces 13 101 14 [1,2,0,9,11,5,10,7,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350447 : Forces 13 101 14 [1,2,13,9,11,5,10,7,0,6,8,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step350448 : Forces 13 101 14 [1,2,0,9,11,5,10,7,13,6,8,4] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step256893 : Forces 13 101 13 [1,2,0,9,11,5,10,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step350446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169319 : Forces 13 101 12 [1,2,0,9,11,5,10,7,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step256893
  decide +kernel

theorem step169320 : Forces 13 101 12 [1,2,0,9,0,5,10,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step103737 : Forces 13 101 11 [1,2,0,9,0,5,10,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step169317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169318⟩, True.intro⟩, step169319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103738 : Forces 13 101 11 [1,2,0,9,0,5,0,7,10,6,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52724 : Forces 13 101 10 [1,2,0,9,0,5,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step103734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103735⟩, True.intro⟩, step103736⟩, True.intro⟩, step103737⟩, True.intro⟩, step103738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52725 : Forces 13 101 10 [1,2,0,0,9,5,0,7,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step52726 : Forces 13 101 10 [1,2,0,0,0,5,9,7,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step52727 : Forces 13 101 10 [1,2,0,0,0,5,0,7,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23599 : Forces 13 101 9 [1,2,0,0,0,5,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step52722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52723⟩, step52724⟩, step52725⟩, True.intro⟩, step52726⟩, True.intro⟩, step52727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10818 : Forces 13 101 8 [1,2,0,0,0,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step23593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23594⟩, step23595⟩, step23596⟩, True.intro⟩, step23597⟩, True.intro⟩, step23598⟩, True.intro⟩, step23599⟩, True.intro⟩
  decide +kernel

theorem step23600 : Forces 13 101 9 [1,2,0,0,0,5,0,0,7,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23601 : Forces 13 101 9 [1,2,8,0,0,5,0,0,7,6,0,4] [] Required := by
  refine priced 10003 [(242,p 0x64c5a862d265528e62678c41862083102),(81,p 0x64c5a862d25d320e61e68c41852082902),(564,p 0x64c5a862d255320e61e68841842082102),(242,p 0x64c5a862d24d320e61e68841842082102),(81,p 0x64c5a862d24d11ce61e68841842082102),(725,p 0x325ad44cf1ce61a2108)] ?_
  decide +kernel

theorem step23602 : Forces 13 101 9 [1,2,0,8,0,5,0,0,7,6,0,4] [] Required := by
  refine priced 10003 [(278,p 0x64c5a862d265728e626414834618830c2),(278,p 0x64c5a862d255320e61e394824418820c2),(833,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step23603 : Forces 13 101 9 [1,2,0,0,8,5,0,0,7,6,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step23604 : Forces 13 101 9 [1,2,0,0,0,5,8,0,7,6,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step23605 : Forces 13 101 9 [1,2,0,0,0,5,0,8,7,6,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23606 : Forces 13 101 9 [1,2,0,0,0,5,0,0,7,6,8,4] [] Required := by
  refine priced 20 [(1,p 0xba641cc3cd24418820c2),(1,p 0xaa241cc3cd24418820c2),(2,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10819 : Forces 13 101 8 [1,2,0,0,0,5,0,0,7,6,0,4] [] Required := by
  refine splitGap ?_ step23600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23601⟩, step23602⟩, step23603⟩, True.intro⟩, step23604⟩, step23605⟩, True.intro⟩, True.intro⟩, step23606⟩, True.intro⟩
  decide +kernel

theorem step23607 : Forces 13 101 9 [1,2,0,0,0,5,0,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23608 : Forces 13 101 9 [1,2,8,0,0,5,0,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step52728 : Forces 13 101 10 [1,2,0,8,0,5,0,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52729 : Forces 13 101 10 [1,2,9,8,0,5,0,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52730 : Forces 13 101 10 [1,2,0,8,9,5,0,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step103739 : Forces 13 101 11 [1,2,0,8,0,5,9,0,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103740 : Forces 13 101 11 [1,2,10,8,0,5,9,0,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step256894 : Forces 13 101 13 [1,2,0,8,10,5,9,0,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step256895 : Forces 13 101 13 [1,2,12,8,10,5,9,0,0,6,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step444599 : Forces 13 101 17 [1,2,0,8,10,5,9,12,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444600 : Forces 13 101 17 [1,2,16,8,10,5,9,12,0,6,7,4] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step450885 : Forces 13 101 20 [1,2,0,8,10,5,9,12,16,6,7,4] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450886 : Forces 13 101 20 [1,2,19,8,10,5,9,12,16,6,7,4] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step450506 : Forces 13 101 19 [1,2,0,8,10,5,9,12,16,6,7,4] [] Required := by
  refine splitGap ?_ step450885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449290 : Forces 13 101 18 [1,2,0,8,10,5,9,12,16,6,7,4] [] Required := by
  refine advance 3 5 ?_ step450506
  decide +kernel

theorem step444601 : Forces 13 101 17 [1,2,0,8,10,5,9,12,16,6,7,4] [] Required := by
  refine advance 9 12 ?_ step449290
  decide +kernel

theorem step432498 : Forces 13 101 16 [1,2,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine splitGap ?_ step444599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404594 : Forces 13 101 15 [1,2,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine advance 4 6 ?_ step432498
  decide +kernel

theorem step350449 : Forces 13 101 14 [1,2,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine advance 5 7 ?_ step404594
  decide +kernel

theorem step256896 : Forces 13 101 13 [1,2,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350449
  decide +kernel

theorem step256897 : Forces 13 101 13 [1,2,0,8,10,5,9,0,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169321 : Forces 13 101 12 [1,2,0,8,10,5,9,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step256894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256896⟩, step256897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103741 : Forces 13 101 11 [1,2,0,8,10,5,9,0,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169321
  decide +kernel

theorem step256898 : Forces 13 101 13 [1,2,0,8,0,5,9,10,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256899 : Forces 13 101 13 [1,2,12,8,0,5,9,10,0,6,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step256900 : Forces 13 101 13 [1,2,0,8,12,5,9,10,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256901 : Forces 13 101 13 [1,2,0,8,0,5,9,10,12,6,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169322 : Forces 13 101 12 [1,2,0,8,0,5,9,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step256898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256899⟩, True.intro⟩, step256900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103742 : Forces 13 101 11 [1,2,0,8,0,5,9,10,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169322
  decide +kernel

theorem step103743 : Forces 13 101 11 [1,2,0,8,0,5,9,0,10,6,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52731 : Forces 13 101 10 [1,2,0,8,0,5,9,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step103739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103740⟩, True.intro⟩, step103741⟩, True.intro⟩, True.intro⟩, step103742⟩, step103743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103744 : Forces 13 101 11 [1,2,0,8,0,5,0,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103745 : Forces 13 101 11 [1,2,10,8,0,5,0,9,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step256902 : Forces 13 101 13 [1,2,0,8,10,5,0,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256903 : Forces 13 101 13 [1,2,12,8,10,5,0,9,0,6,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step256904 : Forces 13 101 13 [1,2,0,8,10,5,12,9,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step256905 : Forces 13 101 13 [1,2,0,8,10,5,0,9,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169323 : Forces 13 101 12 [1,2,0,8,10,5,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step256902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256904⟩, True.intro⟩, step256905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103746 : Forces 13 101 11 [1,2,0,8,10,5,0,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169323
  decide +kernel

theorem step256906 : Forces 13 101 13 [1,2,0,8,0,5,10,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256907 : Forces 13 101 13 [1,2,12,8,0,5,10,9,0,6,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256908 : Forces 13 101 13 [1,2,0,8,12,5,10,9,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256909 : Forces 13 101 13 [1,2,0,8,0,5,10,9,12,6,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169324 : Forces 13 101 12 [1,2,0,8,0,5,10,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step256906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256907⟩, True.intro⟩, step256908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103747 : Forces 13 101 11 [1,2,0,8,0,5,10,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169324
  decide +kernel

theorem step103748 : Forces 13 101 11 [1,2,0,8,0,5,0,9,10,6,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step52732 : Forces 13 101 10 [1,2,0,8,0,5,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step103744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103745⟩, True.intro⟩, step103746⟩, True.intro⟩, step103747⟩, True.intro⟩, step103748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52733 : Forces 13 101 10 [1,2,0,8,0,5,0,0,9,6,7,4] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x55120e61e314824418820c2),(555,p 0x44f1ce61a2948)] ?_
  decide +kernel

theorem step23609 : Forces 13 101 9 [1,2,0,8,0,5,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step52728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52729⟩, True.intro⟩, step52730⟩, True.intro⟩, step52731⟩, step52732⟩, step52733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23610 : Forces 13 101 9 [1,2,0,0,8,5,0,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step23611 : Forces 13 101 9 [1,2,0,0,0,5,8,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step52734 : Forces 13 101 10 [1,2,0,0,0,5,0,8,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52735 : Forces 13 101 10 [1,2,9,0,0,5,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103749 : Forces 13 101 11 [1,2,0,9,0,5,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103750 : Forces 13 101 11 [1,2,10,9,0,5,0,8,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step256910 : Forces 13 101 13 [1,2,0,9,10,5,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256911 : Forces 13 101 13 [1,2,12,9,10,5,0,8,0,6,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step256912 : Forces 13 101 13 [1,2,0,9,10,5,12,8,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step404595 : Forces 13 101 15 [1,2,0,9,10,5,0,8,12,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404596 : Forces 13 101 15 [1,2,14,9,10,5,0,8,12,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404597 : Forces 13 101 15 [1,2,0,9,10,5,14,8,12,6,7,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step350450 : Forces 13 101 14 [1,2,0,9,10,5,0,8,12,6,7,4] [] Required := by
  refine splitGap ?_ step404595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256913 : Forces 13 101 13 [1,2,0,9,10,5,0,8,12,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350450
  decide +kernel

theorem step169325 : Forces 13 101 12 [1,2,0,9,10,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256912⟩, True.intro⟩, step256913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103751 : Forces 13 101 11 [1,2,0,9,10,5,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169325
  decide +kernel

theorem step256914 : Forces 13 101 13 [1,2,0,9,0,5,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256915 : Forces 13 101 13 [1,2,12,9,0,5,10,8,0,6,7,4] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step256916 : Forces 13 101 13 [1,2,0,9,12,5,10,8,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256917 : Forces 13 101 13 [1,2,0,9,0,5,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step169326 : Forces 13 101 12 [1,2,0,9,0,5,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256915⟩, True.intro⟩, step256916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103752 : Forces 13 101 11 [1,2,0,9,0,5,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169326
  decide +kernel

theorem step103753 : Forces 13 101 11 [1,2,0,9,0,5,0,8,10,6,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step52736 : Forces 13 101 10 [1,2,0,9,0,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step103749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103750⟩, True.intro⟩, step103751⟩, True.intro⟩, step103752⟩, True.intro⟩, step103753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103754 : Forces 13 101 11 [1,2,0,0,9,5,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103755 : Forces 13 101 11 [1,2,10,0,9,5,0,8,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step256918 : Forces 13 101 13 [1,2,0,10,9,5,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256919 : Forces 13 101 13 [1,2,12,10,9,5,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step256920 : Forces 13 101 13 [1,2,0,10,9,5,12,8,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step432499 : Forces 13 101 16 [1,2,0,10,9,5,0,8,12,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432500 : Forces 13 101 16 [1,2,15,10,9,5,0,8,12,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432501 : Forces 13 101 16 [1,2,0,10,9,5,15,8,12,6,7,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step404598 : Forces 13 101 15 [1,2,0,10,9,5,0,8,12,6,7,4] [] Required := by
  refine splitGap ?_ step432499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350451 : Forces 13 101 14 [1,2,0,10,9,5,0,8,12,6,7,4] [] Required := by
  refine advance 4 6 ?_ step404598
  decide +kernel

theorem step256921 : Forces 13 101 13 [1,2,0,10,9,5,0,8,12,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350451
  decide +kernel

theorem step169327 : Forces 13 101 12 [1,2,0,10,9,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256920⟩, True.intro⟩, step256921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103756 : Forces 13 101 11 [1,2,0,10,9,5,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step169327
  decide +kernel

theorem step103757 : Forces 13 101 11 [1,2,0,0,9,5,10,8,0,6,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step103758 : Forces 13 101 11 [1,2,0,0,9,5,0,8,10,6,7,4] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step52737 : Forces 13 101 10 [1,2,0,0,9,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step103754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103755⟩, step103756⟩, True.intro⟩, True.intro⟩, step103757⟩, True.intro⟩, step103758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52738 : Forces 13 101 10 [1,2,0,0,0,5,9,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step52739 : Forces 13 101 10 [1,2,0,0,0,5,0,8,9,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23612 : Forces 13 101 9 [1,2,0,0,0,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step52734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52735⟩, step52736⟩, step52737⟩, True.intro⟩, step52738⟩, True.intro⟩, step52739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23613 : Forces 13 101 9 [1,2,0,0,0,5,0,0,8,6,7,4] [] Required := by
  refine priced 20 [(1,p 0xba641cc3cd24418820c2),(1,p 0xaa241cc3cd24418820c2),(2,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10820 : Forces 13 101 8 [1,2,0,0,0,5,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step23607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23608⟩, step23609⟩, step23610⟩, True.intro⟩, step23611⟩, step23612⟩, step23613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10821 : Forces 13 101 8 [1,2,0,0,0,5,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10822 : Forces 13 101 8 [1,2,7,0,0,5,0,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
