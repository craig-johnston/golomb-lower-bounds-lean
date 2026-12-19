import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27274 : Forces 13 101 9 [1,4,0,0,0,0,2,0,0,6,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27275 : Forces 13 101 9 [1,4,8,0,0,0,2,0,0,6,7,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step59023 : Forces 13 101 10 [1,4,0,8,0,0,2,0,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step59024 : Forces 13 101 10 [1,4,9,8,0,0,2,0,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step178733 : Forces 13 101 12 [1,4,0,8,9,0,2,0,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178734 : Forces 13 101 12 [1,4,11,8,9,0,2,0,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step178735 : Forces 13 101 12 [1,4,0,8,9,11,2,0,0,6,7,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178736 : Forces 13 101 12 [1,4,0,8,9,0,2,11,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step178737 : Forces 13 101 12 [1,4,0,8,9,0,2,0,11,6,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step111411 : Forces 13 101 11 [1,4,0,8,9,0,2,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step178733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178734⟩, True.intro⟩, True.intro⟩, step178735⟩, True.intro⟩, step178736⟩, step178737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59025 : Forces 13 101 10 [1,4,0,8,9,0,2,0,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step111411
  decide +kernel

theorem step266671 : Forces 13 101 13 [1,4,0,8,0,9,2,0,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step266672 : Forces 13 101 13 [1,4,12,8,0,9,2,0,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407570 : Forces 13 101 15 [1,4,0,8,12,9,2,0,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step407571 : Forces 13 101 15 [1,4,14,8,12,9,2,0,0,6,7,3] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step407572 : Forces 13 101 15 [1,4,0,8,12,9,2,14,0,6,7,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step407573 : Forces 13 101 15 [1,4,0,8,12,9,2,0,14,6,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step356406 : Forces 13 101 14 [1,4,0,8,12,9,2,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step407570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407572⟩, step407573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266673 : Forces 13 101 13 [1,4,0,8,12,9,2,0,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step356406
  decide +kernel

theorem step266674 : Forces 13 101 13 [1,4,0,8,0,9,2,12,0,6,7,3] [] Required := by
  refine priced 2 [(1,p 0x4a5214a50e18c4),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step266675 : Forces 13 101 13 [1,4,0,8,0,9,2,0,12,6,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step178738 : Forces 13 101 12 [1,4,0,8,0,9,2,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step266671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266672⟩, True.intro⟩, step266673⟩, True.intro⟩, True.intro⟩, step266674⟩, step266675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111412 : Forces 13 101 11 [1,4,0,8,0,9,2,0,0,6,7,3] [] Required := by
  refine advance 5 7 ?_ step178738
  decide +kernel

theorem step59026 : Forces 13 101 10 [1,4,0,8,0,9,2,0,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step111412
  decide +kernel

theorem step266676 : Forces 13 101 13 [1,4,0,8,0,0,2,9,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266677 : Forces 13 101 13 [1,4,12,8,0,0,2,9,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407574 : Forces 13 101 15 [1,4,0,8,12,0,2,9,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433649 : Forces 13 101 16 [1,4,14,8,12,0,2,9,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433650 : Forces 13 101 16 [1,4,14,8,12,15,2,9,0,6,7,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step433651 : Forces 13 101 16 [1,4,14,8,12,0,2,9,15,6,7,3] [] Required := by
  refine collision 0 5 6 11 39 ?_
  decide +kernel

theorem step407575 : Forces 13 101 15 [1,4,14,8,12,0,2,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step433649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433650⟩, True.intro⟩, True.intro⟩, step433651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407576 : Forces 13 101 15 [1,4,0,8,12,14,2,9,0,6,7,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407577 : Forces 13 101 15 [1,4,0,8,12,0,2,9,14,6,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step356407 : Forces 13 101 14 [1,4,0,8,12,0,2,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step407574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407575⟩, True.intro⟩, True.intro⟩, step407576⟩, True.intro⟩, True.intro⟩, step407577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266678 : Forces 13 101 13 [1,4,0,8,12,0,2,9,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step356407
  decide +kernel

theorem step266679 : Forces 13 101 13 [1,4,0,8,0,12,2,9,0,6,7,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step266680 : Forces 13 101 13 [1,4,0,8,0,0,2,9,12,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step178739 : Forces 13 101 12 [1,4,0,8,0,0,2,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step266676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266677⟩, True.intro⟩, step266678⟩, step266679⟩, True.intro⟩, True.intro⟩, step266680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111413 : Forces 13 101 11 [1,4,0,8,0,0,2,9,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step178739
  decide +kernel

theorem step59027 : Forces 13 101 10 [1,4,0,8,0,0,2,9,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step111413
  decide +kernel

theorem step59028 : Forces 13 101 10 [1,4,0,8,0,0,2,0,9,6,7,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step27276 : Forces 13 101 9 [1,4,0,8,0,0,2,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step59023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59024⟩, True.intro⟩, step59025⟩, step59026⟩, True.intro⟩, step59027⟩, step59028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59029 : Forces 13 101 10 [1,4,0,0,8,0,2,0,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59030 : Forces 13 101 10 [1,4,9,0,8,0,2,0,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step178740 : Forces 13 101 12 [1,4,0,9,8,0,2,0,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178741 : Forces 13 101 12 [1,4,11,9,8,0,2,0,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step178742 : Forces 13 101 12 [1,4,0,9,8,11,2,0,0,6,7,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178743 : Forces 13 101 12 [1,4,0,9,8,0,2,11,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step178744 : Forces 13 101 12 [1,4,0,9,8,0,2,0,11,6,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step111414 : Forces 13 101 11 [1,4,0,9,8,0,2,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step178740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178741⟩, True.intro⟩, True.intro⟩, step178742⟩, True.intro⟩, step178743⟩, step178744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59031 : Forces 13 101 10 [1,4,0,9,8,0,2,0,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step111414
  decide +kernel

theorem step59032 : Forces 13 101 10 [1,4,0,0,8,9,2,0,0,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step266681 : Forces 13 101 13 [1,4,0,0,8,0,2,9,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266682 : Forces 13 101 13 [1,4,12,0,8,0,2,9,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407578 : Forces 13 101 15 [1,4,0,12,8,0,2,9,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433652 : Forces 13 101 16 [1,4,14,12,8,0,2,9,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433653 : Forces 13 101 16 [1,4,14,12,8,15,2,9,0,6,7,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step433654 : Forces 13 101 16 [1,4,14,12,8,0,2,9,15,6,7,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step407579 : Forces 13 101 15 [1,4,14,12,8,0,2,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step433652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433653⟩, True.intro⟩, True.intro⟩, step433654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407580 : Forces 13 101 15 [1,4,0,12,8,14,2,9,0,6,7,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407581 : Forces 13 101 15 [1,4,0,12,8,0,2,9,14,6,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step356408 : Forces 13 101 14 [1,4,0,12,8,0,2,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step407578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407579⟩, True.intro⟩, True.intro⟩, step407580⟩, True.intro⟩, True.intro⟩, step407581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266683 : Forces 13 101 13 [1,4,0,12,8,0,2,9,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step356408
  decide +kernel

theorem step266684 : Forces 13 101 13 [1,4,0,0,8,12,2,9,0,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x15252812938b1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step266685 : Forces 13 101 13 [1,4,0,0,8,0,2,9,12,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step178745 : Forces 13 101 12 [1,4,0,0,8,0,2,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step266681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266682⟩, step266683⟩, True.intro⟩, step266684⟩, True.intro⟩, True.intro⟩, step266685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111415 : Forces 13 101 11 [1,4,0,0,8,0,2,9,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step178745
  decide +kernel

theorem step59033 : Forces 13 101 10 [1,4,0,0,8,0,2,9,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step111415
  decide +kernel

theorem step59034 : Forces 13 101 10 [1,4,0,0,8,0,2,0,9,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step27277 : Forces 13 101 9 [1,4,0,0,8,0,2,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step59029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59030⟩, step59031⟩, True.intro⟩, step59032⟩, True.intro⟩, step59033⟩, step59034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27278 : Forces 13 101 9 [1,4,0,0,0,8,2,0,0,6,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27279 : Forces 13 101 9 [1,4,0,0,0,0,2,8,0,6,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27280 : Forces 13 101 9 [1,4,0,0,0,0,2,0,8,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12446 : Forces 13 101 8 [1,4,0,0,0,0,2,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step27274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27275⟩, step27276⟩, step27277⟩, step27278⟩, True.intro⟩, step27279⟩, step27280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12447 : Forces 13 101 8 [1,4,0,0,0,0,2,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27281 : Forces 13 101 9 [1,4,7,0,0,0,2,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step27282 : Forces 13 101 9 [1,4,7,8,0,0,2,0,0,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step111416 : Forces 13 101 11 [1,4,7,0,8,0,2,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111417 : Forces 13 101 11 [1,4,7,10,8,0,2,0,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step111418 : Forces 13 101 11 [1,4,7,0,8,10,2,0,0,0,6,3] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step111419 : Forces 13 101 11 [1,4,7,0,8,0,2,10,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step356409 : Forces 13 101 14 [1,4,7,0,8,0,2,0,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step356410 : Forces 13 101 14 [1,4,7,13,8,0,2,0,10,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step356411 : Forces 13 101 14 [1,4,7,0,8,13,2,0,10,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step356412 : Forces 13 101 14 [1,4,7,0,8,0,2,13,10,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step407582 : Forces 13 101 15 [1,4,7,0,8,0,2,0,10,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407583 : Forces 13 101 15 [1,4,7,14,8,0,2,0,10,13,6,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step407584 : Forces 13 101 15 [1,4,7,0,8,14,2,0,10,13,6,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step433655 : Forces 13 101 16 [1,4,7,0,8,0,2,14,10,13,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433656 : Forces 13 101 16 [1,4,7,15,8,0,2,14,10,13,6,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step433657 : Forces 13 101 16 [1,4,7,0,8,15,2,14,10,13,6,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step407585 : Forces 13 101 15 [1,4,7,0,8,0,2,14,10,13,6,3] [] Required := by
  refine splitGap ?_ step433655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433656⟩, True.intro⟩, step433657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356413 : Forces 13 101 14 [1,4,7,0,8,0,2,0,10,13,6,3] [] Required := by
  refine splitGap ?_ step407582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407583⟩, True.intro⟩, step407584⟩, True.intro⟩, step407585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266686 : Forces 13 101 13 [1,4,7,0,8,0,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step356409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356410⟩, True.intro⟩, step356411⟩, True.intro⟩, step356412⟩, True.intro⟩, step356413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178746 : Forces 13 101 12 [1,4,7,0,8,0,2,0,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step266686
  decide +kernel

theorem step111420 : Forces 13 101 11 [1,4,7,0,8,0,2,0,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step178746
  decide +kernel

theorem step111421 : Forces 13 101 11 [1,4,7,0,8,0,2,0,0,10,6,3] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e44731458a41842082102),(1428,p 0x2689083873182108)] ?_
  decide +kernel

theorem step59035 : Forces 13 101 10 [1,4,7,0,8,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step111416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111417⟩, True.intro⟩, step111418⟩, True.intro⟩, step111419⟩, step111420⟩, step111421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27283 : Forces 13 101 9 [1,4,7,0,8,0,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59035
  decide +kernel

theorem step27284 : Forces 13 101 9 [1,4,7,0,0,8,2,0,0,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step27285 : Forces 13 101 9 [1,4,7,0,0,0,2,8,0,0,6,3] [] Required := by
  refine priced 10000 [(714,p 0x32a92940949c79658a41842082102),(1429,p 0x5c94a47962108),(2857,p 0x5494a47962108),(1429,p 0x152529162108),(1428,p 0x94a4294a)] ?_
  decide +kernel

theorem step27286 : Forces 13 101 9 [1,4,7,0,0,0,2,0,8,0,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x3262924c941c89e58a41842082102),(1428,p 0x529444841c7962108),(1429,p 0x294a)] ?_
  decide +kernel

theorem step27287 : Forces 13 101 9 [1,4,7,0,0,0,2,0,0,8,6,3] [] Required := by
  refine priced 20 [(1,p 0x1744841c79a58841842082102),(3,p 0x5d121071e6962106),(1,p 0x55121071e5962106),(1,p 0x1544841c7962108),(2,p 0x1344841c7962108),(2,p 0x1344841c294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step12448 : Forces 13 101 8 [1,4,7,0,0,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step27281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27282⟩, step27283⟩, step27284⟩, True.intro⟩, step27285⟩, step27286⟩, step27287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27288 : Forces 13 101 9 [1,4,0,7,0,0,2,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step27289 : Forces 13 101 9 [1,4,8,7,0,0,2,0,0,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step111422 : Forces 13 101 11 [1,4,0,7,8,0,2,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111423 : Forces 13 101 11 [1,4,10,7,8,0,2,0,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step178747 : Forces 13 101 12 [1,4,0,7,8,10,2,0,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step178748 : Forces 13 101 12 [1,4,11,7,8,10,2,0,0,0,6,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step178749 : Forces 13 101 12 [1,4,0,7,8,10,2,11,0,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x195494a04a4e2c418820c2),(4285,p 0x2a4a52)] ?_
  decide +kernel

theorem step178750 : Forces 13 101 12 [1,4,0,7,8,10,2,0,11,0,6,3] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x64c5249928388418420a2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step178751 : Forces 13 101 12 [1,4,0,7,8,10,2,0,0,11,6,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step111424 : Forces 13 101 11 [1,4,0,7,8,10,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step178747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178749⟩, step178750⟩, step178751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178752 : Forces 13 101 12 [1,4,0,7,8,0,2,10,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step178753 : Forces 13 101 12 [1,4,11,7,8,0,2,10,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step178754 : Forces 13 101 12 [1,4,0,7,8,11,2,10,0,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x195494a04a4e2c418820c2),(4285,p 0x2a4a52)] ?_
  decide +kernel

theorem step356414 : Forces 13 101 14 [1,4,0,7,8,0,2,10,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356415 : Forces 13 101 14 [1,4,13,7,8,0,2,10,11,0,6,3] [] Required := by
  refine priced 9998 [(435,p 0xc98a48a520528e4c83143988),(435,p 0xc98a48a520528e4473143988),(434,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step356416 : Forces 13 101 14 [1,4,0,7,8,13,2,10,11,0,6,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356417 : Forces 13 101 14 [1,4,0,7,8,0,2,10,11,13,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step266687 : Forces 13 101 13 [1,4,0,7,8,0,2,10,11,0,6,3] [] Required := by
  refine splitGap ?_ step356414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356415⟩, True.intro⟩, True.intro⟩, step356416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178755 : Forces 13 101 12 [1,4,0,7,8,0,2,10,11,0,6,3] [] Required := by
  refine advance 6 8 ?_ step266687
  decide +kernel

theorem step356418 : Forces 13 101 14 [1,4,0,7,8,0,2,10,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356419 : Forces 13 101 14 [1,4,13,7,8,0,2,10,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step356420 : Forces 13 101 14 [1,4,0,7,8,13,2,10,0,11,6,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step407586 : Forces 13 101 15 [1,4,0,7,8,0,2,10,13,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step407587 : Forces 13 101 15 [1,4,14,7,8,0,2,10,13,11,6,3] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step407588 : Forces 13 101 15 [1,4,0,7,8,14,2,10,13,11,6,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step356421 : Forces 13 101 14 [1,4,0,7,8,0,2,10,13,11,6,3] [] Required := by
  refine splitGap ?_ step407586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407587⟩, True.intro⟩, True.intro⟩, step407588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266688 : Forces 13 101 13 [1,4,0,7,8,0,2,10,0,11,6,3] [] Required := by
  refine splitGap ?_ step356418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356419⟩, True.intro⟩, True.intro⟩, step356420⟩, True.intro⟩, True.intro⟩, step356421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178756 : Forces 13 101 12 [1,4,0,7,8,0,2,10,0,11,6,3] [] Required := by
  refine advance 6 8 ?_ step266688
  decide +kernel

theorem step111425 : Forces 13 101 11 [1,4,0,7,8,0,2,10,0,0,6,3] [] Required := by
  refine splitGap ?_ step178752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178753⟩, True.intro⟩, True.intro⟩, step178754⟩, True.intro⟩, True.intro⟩, step178755⟩, step178756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178757 : Forces 13 101 12 [1,4,0,7,8,0,2,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178758 : Forces 13 101 12 [1,4,11,7,8,0,2,0,10,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step266689 : Forces 13 101 13 [1,4,0,7,8,11,2,0,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266690 : Forces 13 101 13 [1,4,12,7,8,11,2,0,10,0,6,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step266691 : Forces 13 101 13 [1,4,0,7,8,11,2,12,10,0,6,3] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266692 : Forces 13 101 13 [1,4,0,7,8,11,2,0,10,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step178759 : Forces 13 101 12 [1,4,0,7,8,11,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step266689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266691⟩, True.intro⟩, step266692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266693 : Forces 13 101 13 [1,4,0,7,8,0,2,11,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step266694 : Forces 13 101 13 [1,4,12,7,8,0,2,11,10,0,6,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step266695 : Forces 13 101 13 [1,4,0,7,8,12,2,11,10,0,6,3] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266696 : Forces 13 101 13 [1,4,0,7,8,0,2,11,10,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step178760 : Forces 13 101 12 [1,4,0,7,8,0,2,11,10,0,6,3] [] Required := by
  refine splitGap ?_ step266693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266694⟩, True.intro⟩, True.intro⟩, step266695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266697 : Forces 13 101 13 [1,4,0,7,8,0,2,0,10,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266698 : Forces 13 101 13 [1,4,12,7,8,0,2,0,10,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step266699 : Forces 13 101 13 [1,4,0,7,8,12,2,0,10,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step266700 : Forces 13 101 13 [1,4,0,7,8,0,2,12,10,11,6,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step178761 : Forces 13 101 12 [1,4,0,7,8,0,2,0,10,11,6,3] [] Required := by
  refine splitGap ?_ step266697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266698⟩, True.intro⟩, True.intro⟩, step266699⟩, True.intro⟩, step266700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111426 : Forces 13 101 11 [1,4,0,7,8,0,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step178757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178758⟩, True.intro⟩, True.intro⟩, step178759⟩, True.intro⟩, step178760⟩, True.intro⟩, step178761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178762 : Forces 13 101 12 [1,4,0,7,8,0,2,0,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178763 : Forces 13 101 12 [1,4,11,7,8,0,2,0,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step178764 : Forces 13 101 12 [1,4,0,7,8,11,2,0,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step266701 : Forces 13 101 13 [1,4,0,7,8,0,2,11,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step266702 : Forces 13 101 13 [1,4,12,7,8,0,2,11,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step449371 : Forces 13 101 18 [1,4,0,7,8,12,2,11,0,10,6,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449372 : Forces 13 101 18 [1,4,17,7,8,12,2,11,0,10,6,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step449373 : Forces 13 101 18 [1,4,0,7,8,12,2,11,17,10,6,3] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step445005 : Forces 13 101 17 [1,4,0,7,8,12,2,11,0,10,6,3] [] Required := by
  refine splitGap ?_ step449371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433658 : Forces 13 101 16 [1,4,0,7,8,12,2,11,0,10,6,3] [] Required := by
  refine advance 9 11 ?_ step445005
  decide +kernel

theorem step407589 : Forces 13 101 15 [1,4,0,7,8,12,2,11,0,10,6,3] [] Required := by
  refine advance 3 5 ?_ step433658
  decide +kernel

theorem step356422 : Forces 13 101 14 [1,4,0,7,8,12,2,11,0,10,6,3] [] Required := by
  refine advance 5 7 ?_ step407589
  decide +kernel

theorem step266703 : Forces 13 101 13 [1,4,0,7,8,12,2,11,0,10,6,3] [] Required := by
  refine advance 6 8 ?_ step356422
  decide +kernel

theorem step266704 : Forces 13 101 13 [1,4,0,7,8,0,2,11,12,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step178765 : Forces 13 101 12 [1,4,0,7,8,0,2,11,0,10,6,3] [] Required := by
  refine splitGap ?_ step266701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266702⟩, True.intro⟩, True.intro⟩, step266703⟩, True.intro⟩, True.intro⟩, step266704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266705 : Forces 13 101 13 [1,4,0,7,8,0,2,0,11,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266706 : Forces 13 101 13 [1,4,12,7,8,0,2,0,11,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step266707 : Forces 13 101 13 [1,4,0,7,8,12,2,0,11,10,6,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step266708 : Forces 13 101 13 [1,4,0,7,8,0,2,12,11,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step178766 : Forces 13 101 12 [1,4,0,7,8,0,2,0,11,10,6,3] [] Required := by
  refine splitGap ?_ step266705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266706⟩, True.intro⟩, True.intro⟩, step266707⟩, True.intro⟩, step266708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111427 : Forces 13 101 11 [1,4,0,7,8,0,2,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step178762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178763⟩, True.intro⟩, True.intro⟩, step178764⟩, True.intro⟩, step178765⟩, step178766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59036 : Forces 13 101 10 [1,4,0,7,8,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step111422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111423⟩, True.intro⟩, True.intro⟩, step111424⟩, True.intro⟩, step111425⟩, step111426⟩, step111427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27290 : Forces 13 101 9 [1,4,0,7,8,0,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59036
  decide +kernel

theorem step178767 : Forces 13 101 12 [1,4,0,7,0,8,2,0,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step178768 : Forces 13 101 12 [1,4,11,7,0,8,2,0,0,0,6,3] [] Required := by
  refine priced 10000 [(333,p 0x6594c941c420c3c72902946),(667,p 0x32ca64a0e21061e3148),(333,p 0x32aa64a0e21061e3148),(667,p 0x32aa64a0e21061e2948)] ?_
  decide +kernel

theorem step266709 : Forces 13 101 13 [1,4,0,7,11,8,2,0,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step266710 : Forces 13 101 13 [1,4,12,7,11,8,2,0,0,0,6,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step266711 : Forces 13 101 13 [1,4,0,7,11,8,2,12,0,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x195c94a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step356423 : Forces 13 101 14 [1,4,0,7,11,8,2,0,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356424 : Forces 13 101 14 [1,4,13,7,11,8,2,0,12,0,6,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step356425 : Forces 13 101 14 [1,4,0,7,11,8,2,13,12,0,6,3] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step356426 : Forces 13 101 14 [1,4,0,7,11,8,2,0,12,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step266712 : Forces 13 101 13 [1,4,0,7,11,8,2,0,12,0,6,3] [] Required := by
  refine splitGap ?_ step356423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356425⟩, True.intro⟩, step356426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266713 : Forces 13 101 13 [1,4,0,7,11,8,2,0,0,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step178769 : Forces 13 101 12 [1,4,0,7,11,8,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step266709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266711⟩, step266712⟩, step266713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266714 : Forces 13 101 13 [1,4,0,7,0,8,2,11,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step266715 : Forces 13 101 13 [1,4,12,7,0,8,2,11,0,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xcaa4a5025271e2948),(1,p 0xca64a5025271e2948),(1,p 0xca64a502527162948)] ?_
  decide +kernel

theorem step266716 : Forces 13 101 13 [1,4,0,7,12,8,2,11,0,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x195c94a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step407590 : Forces 13 101 15 [1,4,0,7,0,8,2,11,12,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407591 : Forces 13 101 15 [1,4,14,7,0,8,2,11,12,0,6,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step407592 : Forces 13 101 15 [1,4,0,7,14,8,2,11,12,0,6,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407593 : Forces 13 101 15 [1,4,0,7,0,8,2,11,12,14,6,3] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step356427 : Forces 13 101 14 [1,4,0,7,0,8,2,11,12,0,6,3] [] Required := by
  refine splitGap ?_ step407590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407591⟩, True.intro⟩, step407592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266717 : Forces 13 101 13 [1,4,0,7,0,8,2,11,12,0,6,3] [] Required := by
  refine advance 6 8 ?_ step356427
  decide +kernel

theorem step266718 : Forces 13 101 13 [1,4,0,7,0,8,2,11,0,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step178770 : Forces 13 101 12 [1,4,0,7,0,8,2,11,0,0,6,3] [] Required := by
  refine splitGap ?_ step266714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266715⟩, True.intro⟩, step266716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266717⟩, step266718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266719 : Forces 13 101 13 [1,4,0,7,0,8,2,0,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step266720 : Forces 13 101 13 [1,4,12,7,0,8,2,0,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x192d49264a0e21061e3948),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step356428 : Forces 13 101 14 [1,4,0,7,12,8,2,0,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356429 : Forces 13 101 14 [1,4,13,7,12,8,2,0,11,0,6,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step356430 : Forces 13 101 14 [1,4,0,7,12,8,2,13,11,0,6,3] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step356431 : Forces 13 101 14 [1,4,0,7,12,8,2,0,11,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step266721 : Forces 13 101 13 [1,4,0,7,12,8,2,0,11,0,6,3] [] Required := by
  refine splitGap ?_ step356428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356430⟩, True.intro⟩, step356431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356432 : Forces 13 101 14 [1,4,0,7,0,8,2,12,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356433 : Forces 13 101 14 [1,4,13,7,0,8,2,12,11,0,6,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step356434 : Forces 13 101 14 [1,4,0,7,13,8,2,12,11,0,6,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step356435 : Forces 13 101 14 [1,4,0,7,0,8,2,12,11,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step266722 : Forces 13 101 13 [1,4,0,7,0,8,2,12,11,0,6,3] [] Required := by
  refine splitGap ?_ step356432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356433⟩, True.intro⟩, step356434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356436 : Forces 13 101 14 [1,4,0,7,0,8,2,0,11,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356437 : Forces 13 101 14 [1,4,13,7,0,8,2,0,11,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step356438 : Forces 13 101 14 [1,4,0,7,13,8,2,0,11,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step356439 : Forces 13 101 14 [1,4,0,7,0,8,2,13,11,12,6,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step266723 : Forces 13 101 13 [1,4,0,7,0,8,2,0,11,12,6,3] [] Required := by
  refine splitGap ?_ step356436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356437⟩, True.intro⟩, step356438⟩, True.intro⟩, True.intro⟩, step356439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178771 : Forces 13 101 12 [1,4,0,7,0,8,2,0,11,0,6,3] [] Required := by
  refine splitGap ?_ step266719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266720⟩, True.intro⟩, step266721⟩, True.intro⟩, True.intro⟩, step266722⟩, True.intro⟩, step266723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266724 : Forces 13 101 13 [1,4,0,7,0,8,2,0,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step266725 : Forces 13 101 13 [1,4,12,7,0,8,2,0,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step266726 : Forces 13 101 13 [1,4,0,7,12,8,2,0,0,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step356440 : Forces 13 101 14 [1,4,0,7,0,8,2,12,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step356441 : Forces 13 101 14 [1,4,13,7,0,8,2,12,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step356442 : Forces 13 101 14 [1,4,0,7,13,8,2,12,0,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step433659 : Forces 13 101 16 [1,4,0,7,0,8,2,12,13,11,6,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433660 : Forces 13 101 16 [1,4,15,7,0,8,2,12,13,11,6,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step433661 : Forces 13 101 16 [1,4,0,7,15,8,2,12,13,11,6,3] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step407594 : Forces 13 101 15 [1,4,0,7,0,8,2,12,13,11,6,3] [] Required := by
  refine splitGap ?_ step433659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433660⟩, True.intro⟩, step433661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356443 : Forces 13 101 14 [1,4,0,7,0,8,2,12,13,11,6,3] [] Required := by
  refine advance 6 8 ?_ step407594
  decide +kernel

theorem step266727 : Forces 13 101 13 [1,4,0,7,0,8,2,12,0,11,6,3] [] Required := by
  refine splitGap ?_ step356440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356441⟩, True.intro⟩, step356442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356444 : Forces 13 101 14 [1,4,0,7,0,8,2,0,12,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356445 : Forces 13 101 14 [1,4,13,7,0,8,2,0,12,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step356446 : Forces 13 101 14 [1,4,0,7,13,8,2,0,12,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step356447 : Forces 13 101 14 [1,4,0,7,0,8,2,13,12,11,6,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step266728 : Forces 13 101 13 [1,4,0,7,0,8,2,0,12,11,6,3] [] Required := by
  refine splitGap ?_ step356444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356445⟩, True.intro⟩, step356446⟩, True.intro⟩, True.intro⟩, step356447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178772 : Forces 13 101 12 [1,4,0,7,0,8,2,0,0,11,6,3] [] Required := by
  refine splitGap ?_ step266724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266725⟩, True.intro⟩, step266726⟩, True.intro⟩, True.intro⟩, step266727⟩, step266728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111428 : Forces 13 101 11 [1,4,0,7,0,8,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step178767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178768⟩, True.intro⟩, step178769⟩, True.intro⟩, True.intro⟩, step178770⟩, step178771⟩, step178772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59037 : Forces 13 101 10 [1,4,0,7,0,8,2,0,0,0,6,3] [] Required := by
  refine advance 5 7 ?_ step111428
  decide +kernel

theorem step27291 : Forces 13 101 9 [1,4,0,7,0,8,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59037
  decide +kernel

end Pure13L101
