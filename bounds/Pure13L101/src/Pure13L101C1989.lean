import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47098 : Forces 13 101 9 [3,1,0,0,0,6,7,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step47099 : Forces 13 101 9 [3,1,8,0,0,6,7,0,0,5,0,2] [] Required := by
  refine priced 10001 [(266,p 0x64c5a8cae520e29062278c41862082902),(106,p 0x64c5a8caa4a0e21061e68841842082102),(266,p 0x64c5a8caa4a0e21061e58841842082102),(107,p 0x64c5a8ca64a0e21061e58841842082102),(957,p 0x3262d4553210710830f2c420c2104),(479,p 0xc96b51521081a2108)] ?_
  decide +kernel

theorem step96613 : Forces 13 101 10 [3,1,0,8,0,6,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step96614 : Forces 13 101 10 [3,1,9,8,0,6,7,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step161554 : Forces 13 101 11 [3,1,0,8,9,6,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161555 : Forces 13 101 11 [3,1,10,8,9,6,7,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step161556 : Forces 13 101 11 [3,1,0,8,9,6,7,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step161557 : Forces 13 101 11 [3,1,0,8,9,6,7,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step161558 : Forces 13 101 11 [3,1,0,8,9,6,7,0,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96615 : Forces 13 101 10 [3,1,0,8,9,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161556⟩, step161557⟩, True.intro⟩, step161558⟩, True.intro⟩
  decide +kernel

theorem step161559 : Forces 13 101 11 [3,1,0,8,0,6,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161560 : Forces 13 101 11 [3,1,10,8,0,6,7,9,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step161561 : Forces 13 101 11 [3,1,0,8,10,6,7,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step161562 : Forces 13 101 11 [3,1,0,8,0,6,7,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step246638 : Forces 13 101 12 [3,1,0,8,0,6,7,9,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step246639 : Forces 13 101 12 [3,1,11,8,0,6,7,9,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step246640 : Forces 13 101 12 [3,1,0,8,11,6,7,9,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step246641 : Forces 13 101 12 [3,1,0,8,0,6,7,9,11,5,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161563 : Forces 13 101 11 [3,1,0,8,0,6,7,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step246638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246639⟩, True.intro⟩, step246640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96616 : Forces 13 101 10 [3,1,0,8,0,6,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step161559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161560⟩, True.intro⟩, step161561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161562⟩, True.intro⟩, step161563⟩, True.intro⟩
  decide +kernel

theorem step96617 : Forces 13 101 10 [3,1,0,8,0,6,7,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step161564 : Forces 13 101 11 [3,1,0,8,0,6,7,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step161565 : Forces 13 101 11 [3,1,10,8,0,6,7,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161566 : Forces 13 101 11 [3,1,0,8,10,6,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step342805 : Forces 13 101 13 [3,1,0,8,0,6,7,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342806 : Forces 13 101 13 [3,1,12,8,0,6,7,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443934 : Forces 13 101 16 [3,1,0,8,12,6,7,10,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443935 : Forces 13 101 16 [3,1,15,8,12,6,7,10,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443936 : Forces 13 101 16 [3,1,0,8,12,6,7,10,15,5,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step430905 : Forces 13 101 15 [3,1,0,8,12,6,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step443934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400821 : Forces 13 101 14 [3,1,0,8,12,6,7,10,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430905
  decide +kernel

theorem step342807 : Forces 13 101 13 [3,1,0,8,12,6,7,10,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step400821
  decide +kernel

theorem step342808 : Forces 13 101 13 [3,1,0,8,0,6,7,10,12,5,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246642 : Forces 13 101 12 [3,1,0,8,0,6,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step342805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342806⟩, True.intro⟩, step342807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161567 : Forces 13 101 11 [3,1,0,8,0,6,7,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246642
  decide +kernel

theorem step161568 : Forces 13 101 11 [3,1,0,8,0,6,7,0,10,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step96618 : Forces 13 101 10 [3,1,0,8,0,6,7,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161565⟩, True.intro⟩, step161566⟩, True.intro⟩, True.intro⟩, step161567⟩, step161568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47100 : Forces 13 101 9 [3,1,0,8,0,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96614⟩, True.intro⟩, step96615⟩, True.intro⟩, True.intro⟩, step96616⟩, step96617⟩, True.intro⟩, step96618⟩, True.intro⟩
  decide +kernel

theorem step96619 : Forces 13 101 10 [3,1,0,0,8,6,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step96620 : Forces 13 101 10 [3,1,9,0,8,6,7,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step96621 : Forces 13 101 10 [3,1,0,9,8,6,7,0,0,5,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4659310714830a41442083c718838c2),(334,p 0xc98b51954941c420c24418820c2),(666,p 0x64c5a8aa2420e1c318818c2),(500,p 0x3262d455121070e18c4)] ?_
  decide +kernel

theorem step96622 : Forces 13 101 10 [3,1,0,0,8,6,7,9,0,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96623 : Forces 13 101 10 [3,1,0,0,8,6,7,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step96624 : Forces 13 101 10 [3,1,0,0,8,6,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47101 : Forces 13 101 9 [3,1,0,0,8,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96620⟩, step96621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96622⟩, step96623⟩, True.intro⟩, step96624⟩, True.intro⟩
  decide +kernel

theorem step96625 : Forces 13 101 10 [3,1,0,0,0,6,7,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96626 : Forces 13 101 10 [3,1,9,0,0,6,7,8,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step161569 : Forces 13 101 11 [3,1,0,9,0,6,7,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161570 : Forces 13 101 11 [3,1,10,9,0,6,7,8,0,5,0,2] [] Required := by
  refine priced 10004 [(541,p 0x19316a326250292714931118a40c51862882942),(270,p 0x19316a2a525025271a2948),(1081,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step161571 : Forces 13 101 11 [3,1,0,9,10,6,7,8,0,5,0,2] [] Required := by
  refine priced 33 [(2,p 0xc98b519312818938a4984a4a3c718830c2),(1,p 0x19316a2a4a5024418818c2)] ?_
  decide +kernel

theorem step161572 : Forces 13 101 11 [3,1,0,9,0,6,7,8,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161573 : Forces 13 101 11 [3,1,0,9,0,6,7,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96627 : Forces 13 101 10 [3,1,0,9,0,6,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161570⟩, True.intro⟩, step161571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161572⟩, True.intro⟩, step161573⟩, True.intro⟩
  decide +kernel

theorem step96628 : Forces 13 101 10 [3,1,0,0,9,6,7,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step96629 : Forces 13 101 10 [3,1,0,0,0,6,7,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step161574 : Forces 13 101 11 [3,1,0,0,0,6,7,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step161575 : Forces 13 101 11 [3,1,10,0,0,6,7,8,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342809 : Forces 13 101 13 [3,1,0,10,0,6,7,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342810 : Forces 13 101 13 [3,1,12,10,0,6,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step450472 : Forces 13 101 18 [3,1,0,10,12,6,7,8,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450473 : Forces 13 101 18 [3,1,17,10,12,6,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step450474 : Forces 13 101 18 [3,1,0,10,12,6,7,8,17,5,9,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step449071 : Forces 13 101 17 [3,1,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step450472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443937 : Forces 13 101 16 [3,1,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step449071
  decide +kernel

theorem step430906 : Forces 13 101 15 [3,1,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step443937
  decide +kernel

theorem step400822 : Forces 13 101 14 [3,1,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430906
  decide +kernel

theorem step342811 : Forces 13 101 13 [3,1,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step400822
  decide +kernel

theorem step342812 : Forces 13 101 13 [3,1,0,10,0,6,7,8,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step246643 : Forces 13 101 12 [3,1,0,10,0,6,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step342809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342810⟩, True.intro⟩, step342811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161576 : Forces 13 101 11 [3,1,0,10,0,6,7,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246643
  decide +kernel

theorem step161577 : Forces 13 101 11 [3,1,0,0,10,6,7,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step161578 : Forces 13 101 11 [3,1,0,0,0,6,7,8,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step96630 : Forces 13 101 10 [3,1,0,0,0,6,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step161574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161575⟩, step161576⟩, step161577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47102 : Forces 13 101 9 [3,1,0,0,0,6,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96626⟩, step96627⟩, step96628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96629⟩, True.intro⟩, step96630⟩, True.intro⟩
  decide +kernel

theorem step47103 : Forces 13 101 9 [3,1,0,0,0,6,7,0,8,5,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step47104 : Forces 13 101 9 [3,1,0,0,0,6,7,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step20527 : Forces 13 101 8 [3,1,0,0,0,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47099⟩, step47100⟩, step47101⟩, True.intro⟩, True.intro⟩, step47102⟩, step47103⟩, True.intro⟩, step47104⟩, True.intro⟩
  decide +kernel

theorem step47105 : Forces 13 101 9 [3,1,0,0,0,6,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47106 : Forces 13 101 9 [3,1,8,0,0,6,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step96631 : Forces 13 101 10 [3,1,0,8,0,6,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96632 : Forces 13 101 10 [3,1,9,8,0,6,0,7,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96633 : Forces 13 101 10 [3,1,0,8,9,6,0,7,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step161579 : Forces 13 101 11 [3,1,0,8,0,6,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161580 : Forces 13 101 11 [3,1,10,8,0,6,9,7,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step161581 : Forces 13 101 11 [3,1,0,8,10,6,9,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step161582 : Forces 13 101 11 [3,1,0,8,0,6,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161583 : Forces 13 101 11 [3,1,0,8,0,6,9,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96634 : Forces 13 101 10 [3,1,0,8,0,6,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161580⟩, True.intro⟩, step161581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161582⟩, True.intro⟩, step161583⟩, True.intro⟩
  decide +kernel

theorem step96635 : Forces 13 101 10 [3,1,0,8,0,6,0,7,9,5,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step161584 : Forces 13 101 11 [3,1,0,8,0,6,0,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161585 : Forces 13 101 11 [3,1,10,8,0,6,0,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161586 : Forces 13 101 11 [3,1,0,8,10,6,0,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step161587 : Forces 13 101 11 [3,1,0,8,0,6,10,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161588 : Forces 13 101 11 [3,1,0,8,0,6,0,7,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96636 : Forces 13 101 10 [3,1,0,8,0,6,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step161584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161585⟩, True.intro⟩, step161586⟩, True.intro⟩, step161587⟩, True.intro⟩, step161588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47107 : Forces 13 101 9 [3,1,0,8,0,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96632⟩, True.intro⟩, step96633⟩, True.intro⟩, step96634⟩, True.intro⟩, step96635⟩, True.intro⟩, step96636⟩, True.intro⟩
  decide +kernel

theorem step96637 : Forces 13 101 10 [3,1,0,0,8,6,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246644 : Forces 13 101 12 [3,1,9,0,8,6,0,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step246645 : Forces 13 101 12 [3,1,9,11,8,6,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step246646 : Forces 13 101 12 [3,1,9,0,8,6,11,7,0,5,0,2] [] Required := by
  refine priced 4 [(1,p 0x19316a2a52502c420c2104)] ?_
  decide +kernel

theorem step246647 : Forces 13 101 12 [3,1,9,0,8,6,0,7,11,5,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step246648 : Forces 13 101 12 [3,1,9,0,8,6,0,7,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step161589 : Forces 13 101 11 [3,1,9,0,8,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step246644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246645⟩, True.intro⟩, True.intro⟩, step246646⟩, True.intro⟩, step246647⟩, True.intro⟩, step246648⟩, True.intro⟩
  decide +kernel

theorem step96638 : Forces 13 101 10 [3,1,9,0,8,6,0,7,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step161589
  decide +kernel

theorem step96639 : Forces 13 101 10 [3,1,0,9,8,6,0,7,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96640 : Forces 13 101 10 [3,1,0,0,8,6,9,7,0,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96641 : Forces 13 101 10 [3,1,0,0,8,6,0,7,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step96642 : Forces 13 101 10 [3,1,0,0,8,6,0,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47108 : Forces 13 101 9 [3,1,0,0,8,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96638⟩, step96639⟩, True.intro⟩, True.intro⟩, step96640⟩, True.intro⟩, step96641⟩, True.intro⟩, step96642⟩, True.intro⟩
  decide +kernel

theorem step96643 : Forces 13 101 10 [3,1,0,0,0,6,8,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96644 : Forces 13 101 10 [3,1,9,0,0,6,8,7,0,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step161590 : Forces 13 101 11 [3,1,0,9,0,6,8,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161591 : Forces 13 101 11 [3,1,10,9,0,6,8,7,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step161592 : Forces 13 101 11 [3,1,0,9,10,6,8,7,0,5,0,2] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step161593 : Forces 13 101 11 [3,1,0,9,0,6,8,7,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161594 : Forces 13 101 11 [3,1,0,9,0,6,8,7,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96645 : Forces 13 101 10 [3,1,0,9,0,6,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161591⟩, True.intro⟩, step161592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161593⟩, True.intro⟩, step161594⟩, True.intro⟩
  decide +kernel

theorem step96646 : Forces 13 101 10 [3,1,0,0,9,6,8,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step96647 : Forces 13 101 10 [3,1,0,0,0,6,8,7,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step96648 : Forces 13 101 10 [3,1,0,0,0,6,8,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47109 : Forces 13 101 9 [3,1,0,0,0,6,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96644⟩, step96645⟩, step96646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96647⟩, True.intro⟩, step96648⟩, True.intro⟩
  decide +kernel

theorem step47110 : Forces 13 101 9 [3,1,0,0,0,6,0,7,8,5,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step96649 : Forces 13 101 10 [3,1,0,0,0,6,0,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96650 : Forces 13 101 10 [3,1,9,0,0,6,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246649 : Forces 13 101 12 [3,1,0,9,0,6,0,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246650 : Forces 13 101 12 [3,1,11,9,0,6,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342813 : Forces 13 101 13 [3,1,0,9,11,6,0,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342814 : Forces 13 101 13 [3,1,12,9,11,6,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430907 : Forces 13 101 15 [3,1,0,9,11,6,12,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430908 : Forces 13 101 15 [3,1,14,9,11,6,12,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430909 : Forces 13 101 15 [3,1,0,9,11,6,12,7,14,5,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step400823 : Forces 13 101 14 [3,1,0,9,11,6,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step430907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342815 : Forces 13 101 13 [3,1,0,9,11,6,12,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400823
  decide +kernel

theorem step342816 : Forces 13 101 13 [3,1,0,9,11,6,0,7,12,5,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246651 : Forces 13 101 12 [3,1,0,9,11,6,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342815⟩, True.intro⟩, step342816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342817 : Forces 13 101 13 [3,1,0,9,0,6,11,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342818 : Forces 13 101 13 [3,1,12,9,0,6,11,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342819 : Forces 13 101 13 [3,1,0,9,12,6,11,7,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342820 : Forces 13 101 13 [3,1,0,9,0,6,11,7,12,5,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246652 : Forces 13 101 12 [3,1,0,9,0,6,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342818⟩, True.intro⟩, step342819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246653 : Forces 13 101 12 [3,1,0,9,0,6,0,7,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161595 : Forces 13 101 11 [3,1,0,9,0,6,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step246649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246650⟩, True.intro⟩, step246651⟩, True.intro⟩, step246652⟩, True.intro⟩, step246653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96651 : Forces 13 101 10 [3,1,0,9,0,6,0,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161595
  decide +kernel

theorem step96652 : Forces 13 101 10 [3,1,0,0,9,6,0,7,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step96653 : Forces 13 101 10 [3,1,0,0,0,6,9,7,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step96654 : Forces 13 101 10 [3,1,0,0,0,6,0,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47111 : Forces 13 101 9 [3,1,0,0,0,6,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step96649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96650⟩, step96651⟩, step96652⟩, True.intro⟩, step96653⟩, True.intro⟩, step96654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20528 : Forces 13 101 8 [3,1,0,0,0,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step47105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47106⟩, step47107⟩, step47108⟩, True.intro⟩, step47109⟩, True.intro⟩, step47110⟩, True.intro⟩, step47111⟩, True.intro⟩
  decide +kernel

theorem step20529 : Forces 13 101 8 [3,1,0,0,0,6,0,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4aa641cc3cd24418820c2)] ?_
  decide +kernel

theorem step47112 : Forces 13 101 9 [3,1,0,0,0,6,0,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47113 : Forces 13 101 9 [3,1,8,0,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161596 : Forces 13 101 11 [3,1,0,8,0,6,0,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161597 : Forces 13 101 11 [3,1,10,8,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246654 : Forces 13 101 12 [3,1,0,8,10,6,0,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step246655 : Forces 13 101 12 [3,1,11,8,10,6,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step246656 : Forces 13 101 12 [3,1,0,8,10,6,11,0,0,5,7,2] [] Required := by
  refine priced 2 [(1,p 0x1521080e18c4),(1,p 0x4210)] ?_
  decide +kernel

theorem step400824 : Forces 13 101 14 [3,1,0,8,10,6,0,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400825 : Forces 13 101 14 [3,1,13,8,10,6,0,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400826 : Forces 13 101 14 [3,1,0,8,10,6,13,11,0,5,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step400827 : Forces 13 101 14 [3,1,0,8,10,6,0,11,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step342821 : Forces 13 101 13 [3,1,0,8,10,6,0,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400826⟩, True.intro⟩, step400827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246657 : Forces 13 101 12 [3,1,0,8,10,6,0,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342821
  decide +kernel

theorem step246658 : Forces 13 101 12 [3,1,0,8,10,6,0,0,11,5,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161598 : Forces 13 101 11 [3,1,0,8,10,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246656⟩, step246657⟩, step246658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246659 : Forces 13 101 12 [3,1,0,8,0,6,10,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step246660 : Forces 13 101 12 [3,1,11,8,0,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400828 : Forces 13 101 14 [3,1,0,8,11,6,10,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step400829 : Forces 13 101 14 [3,1,13,8,11,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443938 : Forces 13 101 16 [3,1,0,8,11,6,10,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443939 : Forces 13 101 16 [3,1,15,8,11,6,10,13,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step443940 : Forces 13 101 16 [3,1,0,8,11,6,10,13,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step430910 : Forces 13 101 15 [3,1,0,8,11,6,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step443938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400830 : Forces 13 101 14 [3,1,0,8,11,6,10,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430910
  decide +kernel

theorem step400831 : Forces 13 101 14 [3,1,0,8,11,6,10,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step342822 : Forces 13 101 13 [3,1,0,8,11,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step400828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400830⟩, step400831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246661 : Forces 13 101 12 [3,1,0,8,11,6,10,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342822
  decide +kernel

theorem step400832 : Forces 13 101 14 [3,1,0,8,0,6,10,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400833 : Forces 13 101 14 [3,1,13,8,0,6,10,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400834 : Forces 13 101 14 [3,1,0,8,13,6,10,11,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step400835 : Forces 13 101 14 [3,1,0,8,0,6,10,11,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342823 : Forces 13 101 13 [3,1,0,8,0,6,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400833⟩, True.intro⟩, step400834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246662 : Forces 13 101 12 [3,1,0,8,0,6,10,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342823
  decide +kernel

theorem step246663 : Forces 13 101 12 [3,1,0,8,0,6,10,0,11,5,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161599 : Forces 13 101 11 [3,1,0,8,0,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246660⟩, True.intro⟩, step246661⟩, True.intro⟩, True.intro⟩, step246662⟩, step246663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246664 : Forces 13 101 12 [3,1,0,8,0,6,0,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246665 : Forces 13 101 12 [3,1,11,8,0,6,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400836 : Forces 13 101 14 [3,1,0,8,11,6,0,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400837 : Forces 13 101 14 [3,1,13,8,11,6,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400838 : Forces 13 101 14 [3,1,0,8,11,6,13,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step400839 : Forces 13 101 14 [3,1,0,8,11,6,0,10,13,5,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step342824 : Forces 13 101 13 [3,1,0,8,11,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400838⟩, True.intro⟩, step400839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246666 : Forces 13 101 12 [3,1,0,8,11,6,0,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342824
  decide +kernel

theorem step400840 : Forces 13 101 14 [3,1,0,8,0,6,11,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400841 : Forces 13 101 14 [3,1,13,8,0,6,11,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400842 : Forces 13 101 14 [3,1,0,8,13,6,11,10,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step400843 : Forces 13 101 14 [3,1,0,8,0,6,11,10,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342825 : Forces 13 101 13 [3,1,0,8,0,6,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400841⟩, True.intro⟩, step400842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246667 : Forces 13 101 12 [3,1,0,8,0,6,11,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342825
  decide +kernel

theorem step246668 : Forces 13 101 12 [3,1,0,8,0,6,0,10,11,5,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step161600 : Forces 13 101 11 [3,1,0,8,0,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step246664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246665⟩, True.intro⟩, step246666⟩, True.intro⟩, step246667⟩, True.intro⟩, step246668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161601 : Forces 13 101 11 [3,1,0,8,0,6,0,0,10,5,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x5d320e61e314824418820c2),(556,p 0x5511ce61e314824418820c2),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step96655 : Forces 13 101 10 [3,1,0,8,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step161596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161597⟩, True.intro⟩, step161598⟩, True.intro⟩, step161599⟩, step161600⟩, step161601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47114 : Forces 13 101 9 [3,1,0,8,0,6,0,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96655
  decide +kernel

theorem step47115 : Forces 13 101 9 [3,1,0,0,8,6,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step47116 : Forces 13 101 9 [3,1,0,0,0,6,8,0,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step161602 : Forces 13 101 11 [3,1,0,0,0,6,0,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161603 : Forces 13 101 11 [3,1,10,0,0,6,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246669 : Forces 13 101 12 [3,1,0,10,0,6,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246670 : Forces 13 101 12 [3,1,11,10,0,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400844 : Forces 13 101 14 [3,1,0,10,11,6,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400845 : Forces 13 101 14 [3,1,13,10,11,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400846 : Forces 13 101 14 [3,1,0,10,11,6,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step400847 : Forces 13 101 14 [3,1,0,10,11,6,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342826 : Forces 13 101 13 [3,1,0,10,11,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400846⟩, True.intro⟩, step400847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246671 : Forces 13 101 12 [3,1,0,10,11,6,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342826
  decide +kernel

theorem step400848 : Forces 13 101 14 [3,1,0,10,0,6,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400849 : Forces 13 101 14 [3,1,13,10,0,6,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400850 : Forces 13 101 14 [3,1,0,10,13,6,11,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step400851 : Forces 13 101 14 [3,1,0,10,0,6,11,8,13,5,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step342827 : Forces 13 101 13 [3,1,0,10,0,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400849⟩, True.intro⟩, step400850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246672 : Forces 13 101 12 [3,1,0,10,0,6,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342827
  decide +kernel

theorem step246673 : Forces 13 101 12 [3,1,0,10,0,6,0,8,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161604 : Forces 13 101 11 [3,1,0,10,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246670⟩, True.intro⟩, step246671⟩, True.intro⟩, step246672⟩, True.intro⟩, step246673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246674 : Forces 13 101 12 [3,1,0,0,10,6,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246675 : Forces 13 101 12 [3,1,11,0,10,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400852 : Forces 13 101 14 [3,1,0,11,10,6,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step400853 : Forces 13 101 14 [3,1,13,11,10,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400854 : Forces 13 101 14 [3,1,0,11,10,6,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step400855 : Forces 13 101 14 [3,1,0,11,10,6,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step342828 : Forces 13 101 13 [3,1,0,11,10,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400854⟩, True.intro⟩, step400855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246676 : Forces 13 101 12 [3,1,0,11,10,6,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342828
  decide +kernel

theorem step400856 : Forces 13 101 14 [3,1,0,0,10,6,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400857 : Forces 13 101 14 [3,1,13,0,10,6,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443941 : Forces 13 101 16 [3,1,0,13,10,6,11,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443942 : Forces 13 101 16 [3,1,15,13,10,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step443943 : Forces 13 101 16 [3,1,0,13,10,6,11,8,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step430911 : Forces 13 101 15 [3,1,0,13,10,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step443941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400858 : Forces 13 101 14 [3,1,0,13,10,6,11,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430911
  decide +kernel

theorem step400859 : Forces 13 101 14 [3,1,0,0,10,6,11,8,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step342829 : Forces 13 101 13 [3,1,0,0,10,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400857⟩, step400858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246677 : Forces 13 101 12 [3,1,0,0,10,6,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342829
  decide +kernel

theorem step246678 : Forces 13 101 12 [3,1,0,0,10,6,0,8,11,5,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161605 : Forces 13 101 11 [3,1,0,0,10,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246675⟩, step246676⟩, True.intro⟩, True.intro⟩, step246677⟩, True.intro⟩, step246678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246679 : Forces 13 101 12 [3,1,0,0,0,6,10,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step246680 : Forces 13 101 12 [3,1,11,0,0,6,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400860 : Forces 13 101 14 [3,1,0,11,0,6,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400861 : Forces 13 101 14 [3,1,13,11,0,6,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400862 : Forces 13 101 14 [3,1,0,11,13,6,10,8,0,5,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step400863 : Forces 13 101 14 [3,1,0,11,0,6,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342830 : Forces 13 101 13 [3,1,0,11,0,6,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step400860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400861⟩, True.intro⟩, step400862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246681 : Forces 13 101 12 [3,1,0,11,0,6,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342830
  decide +kernel

theorem step246682 : Forces 13 101 12 [3,1,0,0,11,6,10,8,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step246683 : Forces 13 101 12 [3,1,0,0,0,6,10,8,11,5,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161606 : Forces 13 101 11 [3,1,0,0,0,6,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step246679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246680⟩, step246681⟩, step246682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161607 : Forces 13 101 11 [3,1,0,0,0,6,0,8,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96656 : Forces 13 101 10 [3,1,0,0,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step161602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161603⟩, step161604⟩, step161605⟩, True.intro⟩, step161606⟩, True.intro⟩, step161607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47117 : Forces 13 101 9 [3,1,0,0,0,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96656
  decide +kernel

theorem step47118 : Forces 13 101 9 [3,1,0,0,0,6,0,0,8,5,7,2] [] Required := by
  refine priced 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20530 : Forces 13 101 8 [3,1,0,0,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step47112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47113⟩, step47114⟩, step47115⟩, True.intro⟩, step47116⟩, step47117⟩, step47118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20531 : Forces 13 101 8 [3,1,0,0,0,0,6,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20532 : Forces 13 101 8 [3,1,7,0,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 10001 [(667,p 0xc98b51954a41c8a268a41852082902),(333,p 0xc98b51954941c89e58841842082102),(333,p 0xc98b5154c841c89e58841842082102),(667,p 0xc98b51544841c79a2108)] ?_
  decide +kernel

end Pure13L101
