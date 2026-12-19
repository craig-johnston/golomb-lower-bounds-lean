import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89028 : Forces 13 101 10 [1,7,0,0,6,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step151617 : Forces 13 101 11 [1,7,9,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step151618 : Forces 13 101 11 [1,7,9,10,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step151619 : Forces 13 101 11 [1,7,9,0,6,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step231577 : Forces 13 101 12 [1,7,9,0,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step231578 : Forces 13 101 12 [1,7,9,11,6,0,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step231579 : Forces 13 101 12 [1,7,9,0,6,11,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step326019 : Forces 13 101 13 [1,7,9,0,6,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step326020 : Forces 13 101 13 [1,7,9,12,6,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step326021 : Forces 13 101 13 [1,7,9,0,6,12,4,10,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326022 : Forces 13 101 13 [1,7,9,0,6,0,4,10,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231580 : Forces 13 101 12 [1,7,9,0,6,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step326019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326020⟩, True.intro⟩, step326021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231581 : Forces 13 101 12 [1,7,9,0,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151620 : Forces 13 101 11 [1,7,9,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231578⟩, True.intro⟩, step231579⟩, True.intro⟩, True.intro⟩, step231580⟩, step231581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231582 : Forces 13 101 12 [1,7,9,0,6,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step231583 : Forces 13 101 12 [1,7,9,11,6,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step231584 : Forces 13 101 12 [1,7,9,0,6,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step326023 : Forces 13 101 13 [1,7,9,0,6,0,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step326024 : Forces 13 101 13 [1,7,9,12,6,0,4,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step326025 : Forces 13 101 13 [1,7,9,0,6,12,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326026 : Forces 13 101 13 [1,7,9,0,6,0,4,11,10,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231585 : Forces 13 101 12 [1,7,9,0,6,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step326023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326024⟩, True.intro⟩, step326025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231586 : Forces 13 101 12 [1,7,9,0,6,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151621 : Forces 13 101 11 [1,7,9,0,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231583⟩, True.intro⟩, step231584⟩, True.intro⟩, step231585⟩, True.intro⟩, step231586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231587 : Forces 13 101 12 [1,7,9,0,6,0,4,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step231588 : Forces 13 101 12 [1,7,9,11,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step231589 : Forces 13 101 12 [1,7,9,0,6,11,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step231590 : Forces 13 101 12 [1,7,9,0,6,0,4,11,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step326027 : Forces 13 101 13 [1,7,9,0,6,0,4,0,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step326028 : Forces 13 101 13 [1,7,9,12,6,0,4,0,11,10,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step326029 : Forces 13 101 13 [1,7,9,0,6,12,4,0,11,10,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326030 : Forces 13 101 13 [1,7,9,0,6,0,4,12,11,10,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step231591 : Forces 13 101 12 [1,7,9,0,6,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step326027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326028⟩, True.intro⟩, step326029⟩, True.intro⟩, step326030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151622 : Forces 13 101 11 [1,7,9,0,6,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step231587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231588⟩, True.intro⟩, step231589⟩, True.intro⟩, step231590⟩, step231591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89029 : Forces 13 101 10 [1,7,9,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151618⟩, True.intro⟩, step151619⟩, True.intro⟩, step151620⟩, step151621⟩, step151622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151623 : Forces 13 101 11 [1,7,0,9,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step231592 : Forces 13 101 12 [1,7,10,9,6,0,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step231593 : Forces 13 101 12 [1,7,10,9,6,11,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step231594 : Forces 13 101 12 [1,7,10,9,6,0,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step326031 : Forces 13 101 13 [1,7,10,9,6,0,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326032 : Forces 13 101 13 [1,7,10,9,6,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step326033 : Forces 13 101 13 [1,7,10,9,6,0,4,12,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step326034 : Forces 13 101 13 [1,7,10,9,6,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231595 : Forces 13 101 12 [1,7,10,9,6,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326032⟩, True.intro⟩, step326033⟩, True.intro⟩, step326034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231596 : Forces 13 101 12 [1,7,10,9,6,0,4,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x65325071e398a),(2,p 0x1344841c398c)] ?_
  decide +kernel

theorem step151624 : Forces 13 101 11 [1,7,10,9,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231593⟩, True.intro⟩, step231594⟩, step231595⟩, step231596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231597 : Forces 13 101 12 [1,7,0,9,6,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231598 : Forces 13 101 12 [1,7,11,9,6,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step231599 : Forces 13 101 12 [1,7,0,9,6,10,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step326035 : Forces 13 101 13 [1,7,0,9,6,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326036 : Forces 13 101 13 [1,7,12,9,6,10,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step326037 : Forces 13 101 13 [1,7,0,9,6,10,4,12,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step326038 : Forces 13 101 13 [1,7,0,9,6,10,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step231600 : Forces 13 101 12 [1,7,0,9,6,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326037⟩, True.intro⟩, step326038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231601 : Forces 13 101 12 [1,7,0,9,6,10,4,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step151625 : Forces 13 101 11 [1,7,0,9,6,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231599⟩, step231600⟩, step231601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231602 : Forces 13 101 12 [1,7,0,9,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step326039 : Forces 13 101 13 [1,7,11,9,6,0,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step326040 : Forces 13 101 13 [1,7,11,9,6,12,4,10,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step326041 : Forces 13 101 13 [1,7,11,9,6,0,4,10,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step326042 : Forces 13 101 13 [1,7,11,9,6,0,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step231603 : Forces 13 101 12 [1,7,11,9,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step326039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326040⟩, True.intro⟩, True.intro⟩, step326041⟩, step326042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231604 : Forces 13 101 12 [1,7,0,9,6,11,4,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step326043 : Forces 13 101 13 [1,7,0,9,6,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326044 : Forces 13 101 13 [1,7,12,9,6,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step392335 : Forces 13 101 14 [1,7,0,9,6,12,4,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392336 : Forces 13 101 14 [1,7,13,9,6,12,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step392337 : Forces 13 101 14 [1,7,0,9,6,12,4,10,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326045 : Forces 13 101 13 [1,7,0,9,6,12,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step392335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326046 : Forces 13 101 13 [1,7,0,9,6,0,4,10,11,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step231605 : Forces 13 101 12 [1,7,0,9,6,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step326043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326044⟩, True.intro⟩, True.intro⟩, step326045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231606 : Forces 13 101 12 [1,7,0,9,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151626 : Forces 13 101 11 [1,7,0,9,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231603⟩, True.intro⟩, True.intro⟩, step231604⟩, True.intro⟩, True.intro⟩, step231605⟩, step231606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231607 : Forces 13 101 12 [1,7,0,9,6,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326047 : Forces 13 101 13 [1,7,11,9,6,0,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326048 : Forces 13 101 13 [1,7,11,9,6,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step326049 : Forces 13 101 13 [1,7,11,9,6,0,4,12,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step326050 : Forces 13 101 13 [1,7,11,9,6,0,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step231608 : Forces 13 101 12 [1,7,11,9,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step326047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326048⟩, True.intro⟩, step326049⟩, True.intro⟩, step326050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231609 : Forces 13 101 12 [1,7,0,9,6,11,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step231610 : Forces 13 101 12 [1,7,0,9,6,0,4,11,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step326051 : Forces 13 101 13 [1,7,0,9,6,0,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326052 : Forces 13 101 13 [1,7,12,9,6,0,4,0,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step326053 : Forces 13 101 13 [1,7,0,9,6,12,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326054 : Forces 13 101 13 [1,7,0,9,6,0,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231611 : Forces 13 101 12 [1,7,0,9,6,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step326051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326052⟩, True.intro⟩, True.intro⟩, step326053⟩, True.intro⟩, step326054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151627 : Forces 13 101 11 [1,7,0,9,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231608⟩, True.intro⟩, True.intro⟩, step231609⟩, True.intro⟩, step231610⟩, True.intro⟩, step231611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151628 : Forces 13 101 11 [1,7,0,9,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89030 : Forces 13 101 10 [1,7,0,9,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151624⟩, True.intro⟩, True.intro⟩, step151625⟩, True.intro⟩, step151626⟩, step151627⟩, step151628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151629 : Forces 13 101 11 [1,7,0,0,6,9,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step231612 : Forces 13 101 12 [1,7,10,0,6,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step231613 : Forces 13 101 12 [1,7,10,11,6,9,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step231614 : Forces 13 101 12 [1,7,10,0,6,9,4,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step326055 : Forces 13 101 13 [1,7,10,0,6,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326056 : Forces 13 101 13 [1,7,10,12,6,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step427199 : Forces 13 101 15 [1,7,10,0,6,9,4,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427200 : Forces 13 101 15 [1,7,10,14,6,9,4,12,11,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step427201 : Forces 13 101 15 [1,7,10,0,6,9,4,12,11,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step392338 : Forces 13 101 14 [1,7,10,0,6,9,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step427199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326057 : Forces 13 101 13 [1,7,10,0,6,9,4,12,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392338
  decide +kernel

theorem step326058 : Forces 13 101 13 [1,7,10,0,6,9,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231615 : Forces 13 101 12 [1,7,10,0,6,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326057⟩, True.intro⟩, step326058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231616 : Forces 13 101 12 [1,7,10,0,6,9,4,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1944841c2908),(1,p 0x1544841c2908),(2,p 0x1344841c2908)] ?_
  decide +kernel

theorem step151630 : Forces 13 101 11 [1,7,10,0,6,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231614⟩, step231615⟩, step231616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231617 : Forces 13 101 12 [1,7,0,10,6,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231618 : Forces 13 101 12 [1,7,11,10,6,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step231619 : Forces 13 101 12 [1,7,0,10,6,9,4,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step326059 : Forces 13 101 13 [1,7,0,10,6,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326060 : Forces 13 101 13 [1,7,12,10,6,9,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step326061 : Forces 13 101 13 [1,7,0,10,6,9,4,12,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step326062 : Forces 13 101 13 [1,7,0,10,6,9,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step231620 : Forces 13 101 12 [1,7,0,10,6,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326061⟩, True.intro⟩, step326062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231621 : Forces 13 101 12 [1,7,0,10,6,9,4,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151631 : Forces 13 101 11 [1,7,0,10,6,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231619⟩, step231620⟩, step231621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231622 : Forces 13 101 12 [1,7,0,0,6,9,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step231623 : Forces 13 101 12 [1,7,11,0,6,9,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step326063 : Forces 13 101 13 [1,7,0,11,6,9,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step326064 : Forces 13 101 13 [1,7,12,11,6,9,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step326065 : Forces 13 101 13 [1,7,0,11,6,9,4,10,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step326066 : Forces 13 101 13 [1,7,0,11,6,9,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231624 : Forces 13 101 12 [1,7,0,11,6,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step326063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326065⟩, step326066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326067 : Forces 13 101 13 [1,7,0,0,6,9,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326068 : Forces 13 101 13 [1,7,12,0,6,9,4,10,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step448731 : Forces 13 101 17 [1,7,0,12,6,9,4,10,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step448732 : Forces 13 101 17 [1,7,16,12,6,9,4,10,11,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step448733 : Forces 13 101 17 [1,7,0,12,6,9,4,10,11,16,3,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step442602 : Forces 13 101 16 [1,7,0,12,6,9,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step448731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427202 : Forces 13 101 15 [1,7,0,12,6,9,4,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step442602
  decide +kernel

theorem step392339 : Forces 13 101 14 [1,7,0,12,6,9,4,10,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427202
  decide +kernel

theorem step326069 : Forces 13 101 13 [1,7,0,12,6,9,4,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392339
  decide +kernel

theorem step326070 : Forces 13 101 13 [1,7,0,0,6,9,4,10,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step231625 : Forces 13 101 12 [1,7,0,0,6,9,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step326067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326068⟩, step326069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231626 : Forces 13 101 12 [1,7,0,0,6,9,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151632 : Forces 13 101 11 [1,7,0,0,6,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231623⟩, step231624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231625⟩, step231626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231627 : Forces 13 101 12 [1,7,0,0,6,9,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step231628 : Forces 13 101 12 [1,7,11,0,6,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step326071 : Forces 13 101 13 [1,7,0,11,6,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326072 : Forces 13 101 13 [1,7,12,11,6,9,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step326073 : Forces 13 101 13 [1,7,0,11,6,9,4,12,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step326074 : Forces 13 101 13 [1,7,0,11,6,9,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231629 : Forces 13 101 12 [1,7,0,11,6,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step326071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326073⟩, True.intro⟩, step326074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231630 : Forces 13 101 12 [1,7,0,0,6,9,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step231631 : Forces 13 101 12 [1,7,0,0,6,9,4,0,10,11,3,2] [] Required := by
  refine priced 8 [(2,p 0x890838b1c318818c2),(2,p 0x1121071618c6)] ?_
  decide +kernel

theorem step151633 : Forces 13 101 11 [1,7,0,0,6,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231628⟩, step231629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231630⟩, True.intro⟩, step231631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151634 : Forces 13 101 11 [1,7,0,0,6,9,4,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89031 : Forces 13 101 10 [1,7,0,0,6,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151630⟩, step151631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151632⟩, step151633⟩, step151634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151635 : Forces 13 101 11 [1,7,0,0,6,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step231632 : Forces 13 101 12 [1,7,10,0,6,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step231633 : Forces 13 101 12 [1,7,10,11,6,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step231634 : Forces 13 101 12 [1,7,10,0,6,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step326075 : Forces 13 101 13 [1,7,10,0,6,0,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step326076 : Forces 13 101 13 [1,7,10,12,6,0,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step326077 : Forces 13 101 13 [1,7,10,0,6,12,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step326078 : Forces 13 101 13 [1,7,10,0,6,0,4,9,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231635 : Forces 13 101 12 [1,7,10,0,6,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step326075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326076⟩, True.intro⟩, step326077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326079 : Forces 13 101 13 [1,7,10,0,6,0,4,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step326080 : Forces 13 101 13 [1,7,10,12,6,0,4,9,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step326081 : Forces 13 101 13 [1,7,10,0,6,12,4,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step442603 : Forces 13 101 16 [1,7,10,0,6,0,4,9,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step442604 : Forces 13 101 16 [1,7,10,15,6,0,4,9,12,11,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step442605 : Forces 13 101 16 [1,7,10,0,6,15,4,9,12,11,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step427203 : Forces 13 101 15 [1,7,10,0,6,0,4,9,12,11,3,2] [] Required := by
  refine splitGap ?_ step442603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442604⟩, True.intro⟩, step442605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392340 : Forces 13 101 14 [1,7,10,0,6,0,4,9,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427203
  decide +kernel

theorem step326082 : Forces 13 101 13 [1,7,10,0,6,0,4,9,12,11,3,2] [] Required := by
  refine advance 6 8 ?_ step392340
  decide +kernel

theorem step231636 : Forces 13 101 12 [1,7,10,0,6,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step326079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326080⟩, True.intro⟩, step326081⟩, True.intro⟩, True.intro⟩, step326082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151636 : Forces 13 101 11 [1,7,10,0,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231633⟩, True.intro⟩, step231634⟩, True.intro⟩, True.intro⟩, step231635⟩, step231636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231637 : Forces 13 101 12 [1,7,0,10,6,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step326083 : Forces 13 101 13 [1,7,11,10,6,0,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step326084 : Forces 13 101 13 [1,7,11,10,6,12,4,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step326085 : Forces 13 101 13 [1,7,11,10,6,0,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step427204 : Forces 13 101 15 [1,7,11,10,6,0,4,9,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427205 : Forces 13 101 15 [1,7,11,10,6,14,4,9,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step427206 : Forces 13 101 15 [1,7,11,10,6,0,4,9,14,12,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step392341 : Forces 13 101 14 [1,7,11,10,6,0,4,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step427204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427205⟩, True.intro⟩, True.intro⟩, step427206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326086 : Forces 13 101 13 [1,7,11,10,6,0,4,9,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step392341
  decide +kernel

theorem step231638 : Forces 13 101 12 [1,7,11,10,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step326083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326084⟩, True.intro⟩, True.intro⟩, step326085⟩, step326086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326087 : Forces 13 101 13 [1,7,0,10,6,11,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step326088 : Forces 13 101 13 [1,7,12,10,6,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step326089 : Forces 13 101 13 [1,7,0,10,6,11,4,9,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step326090 : Forces 13 101 13 [1,7,0,10,6,11,4,9,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231639 : Forces 13 101 12 [1,7,0,10,6,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step326087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326089⟩, step326090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326091 : Forces 13 101 13 [1,7,0,10,6,0,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326092 : Forces 13 101 13 [1,7,12,10,6,0,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step326093 : Forces 13 101 13 [1,7,0,10,6,12,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step326094 : Forces 13 101 13 [1,7,0,10,6,0,4,9,11,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step231640 : Forces 13 101 12 [1,7,0,10,6,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step326091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326092⟩, True.intro⟩, True.intro⟩, step326093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231641 : Forces 13 101 12 [1,7,0,10,6,0,4,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151637 : Forces 13 101 11 [1,7,0,10,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231638⟩, True.intro⟩, True.intro⟩, step231639⟩, True.intro⟩, True.intro⟩, step231640⟩, step231641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231642 : Forces 13 101 12 [1,7,0,0,6,10,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step231643 : Forces 13 101 12 [1,7,11,0,6,10,4,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step326095 : Forces 13 101 13 [1,7,0,11,6,10,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step326096 : Forces 13 101 13 [1,7,12,11,6,10,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step442606 : Forces 13 101 16 [1,7,0,11,6,10,4,9,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442607 : Forces 13 101 16 [1,7,15,11,6,10,4,9,12,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step442608 : Forces 13 101 16 [1,7,0,11,6,10,4,9,12,15,3,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step427207 : Forces 13 101 15 [1,7,0,11,6,10,4,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step442606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392342 : Forces 13 101 14 [1,7,0,11,6,10,4,9,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step427207
  decide +kernel

theorem step326097 : Forces 13 101 13 [1,7,0,11,6,10,4,9,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392342
  decide +kernel

theorem step326098 : Forces 13 101 13 [1,7,0,11,6,10,4,9,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231644 : Forces 13 101 12 [1,7,0,11,6,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step326095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326097⟩, step326098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231645 : Forces 13 101 12 [1,7,0,0,6,10,4,9,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step231646 : Forces 13 101 12 [1,7,0,0,6,10,4,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step151638 : Forces 13 101 11 [1,7,0,0,6,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231643⟩, step231644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231645⟩, step231646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231647 : Forces 13 101 12 [1,7,0,0,6,0,4,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step231648 : Forces 13 101 12 [1,7,11,0,6,0,4,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step326099 : Forces 13 101 13 [1,7,0,11,6,0,4,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326100 : Forces 13 101 13 [1,7,12,11,6,0,4,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step427208 : Forces 13 101 15 [1,7,0,11,6,12,4,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427209 : Forces 13 101 15 [1,7,14,11,6,12,4,9,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step427210 : Forces 13 101 15 [1,7,0,11,6,12,4,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392343 : Forces 13 101 14 [1,7,0,11,6,12,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step427208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326101 : Forces 13 101 13 [1,7,0,11,6,12,4,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392343
  decide +kernel

theorem step326102 : Forces 13 101 13 [1,7,0,11,6,0,4,9,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231649 : Forces 13 101 12 [1,7,0,11,6,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step326099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326100⟩, True.intro⟩, True.intro⟩, step326101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326103 : Forces 13 101 13 [1,7,0,0,6,11,4,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326104 : Forces 13 101 13 [1,7,12,0,6,11,4,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step427211 : Forces 13 101 15 [1,7,0,12,6,11,4,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427212 : Forces 13 101 15 [1,7,14,12,6,11,4,9,10,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step427213 : Forces 13 101 15 [1,7,0,12,6,11,4,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392344 : Forces 13 101 14 [1,7,0,12,6,11,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step427211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326105 : Forces 13 101 13 [1,7,0,12,6,11,4,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392344
  decide +kernel

theorem step326106 : Forces 13 101 13 [1,7,0,0,6,11,4,9,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231650 : Forces 13 101 12 [1,7,0,0,6,11,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step326103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326104⟩, step326105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231651 : Forces 13 101 12 [1,7,0,0,6,0,4,9,10,11,3,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151639 : Forces 13 101 11 [1,7,0,0,6,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step231647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231648⟩, step231649⟩, True.intro⟩, step231650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151640 : Forces 13 101 11 [1,7,0,0,6,0,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89032 : Forces 13 101 10 [1,7,0,0,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151636⟩, step151637⟩, True.intro⟩, step151638⟩, True.intro⟩, True.intro⟩, step151639⟩, step151640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151641 : Forces 13 101 11 [1,7,0,0,6,0,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231652 : Forces 13 101 12 [1,7,10,0,6,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step231653 : Forces 13 101 12 [1,7,10,11,6,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step231654 : Forces 13 101 12 [1,7,10,0,6,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step326107 : Forces 13 101 13 [1,7,10,0,6,0,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step326108 : Forces 13 101 13 [1,7,10,12,6,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step326109 : Forces 13 101 13 [1,7,10,0,6,12,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step326110 : Forces 13 101 13 [1,7,10,0,6,0,4,11,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231655 : Forces 13 101 12 [1,7,10,0,6,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step326107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326108⟩, True.intro⟩, step326109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326111 : Forces 13 101 13 [1,7,10,0,6,0,4,0,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step326112 : Forces 13 101 13 [1,7,10,12,6,0,4,0,9,11,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step326113 : Forces 13 101 13 [1,7,10,0,6,12,4,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326114 : Forces 13 101 13 [1,7,10,0,6,0,4,12,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231656 : Forces 13 101 12 [1,7,10,0,6,0,4,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step326111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326112⟩, True.intro⟩, step326113⟩, True.intro⟩, step326114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151642 : Forces 13 101 11 [1,7,10,0,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231653⟩, True.intro⟩, step231654⟩, True.intro⟩, step231655⟩, True.intro⟩, step231656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231657 : Forces 13 101 12 [1,7,0,10,6,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326115 : Forces 13 101 13 [1,7,11,10,6,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326116 : Forces 13 101 13 [1,7,11,10,6,12,4,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step326117 : Forces 13 101 13 [1,7,11,10,6,0,4,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step326118 : Forces 13 101 13 [1,7,11,10,6,0,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step231658 : Forces 13 101 12 [1,7,11,10,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step326115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326116⟩, True.intro⟩, step326117⟩, True.intro⟩, step326118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326119 : Forces 13 101 13 [1,7,0,10,6,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326120 : Forces 13 101 13 [1,7,12,10,6,11,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step326121 : Forces 13 101 13 [1,7,0,10,6,11,4,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step326122 : Forces 13 101 13 [1,7,0,10,6,11,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231659 : Forces 13 101 12 [1,7,0,10,6,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step326119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326121⟩, True.intro⟩, step326122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326123 : Forces 13 101 13 [1,7,0,10,6,0,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326124 : Forces 13 101 13 [1,7,12,10,6,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step326125 : Forces 13 101 13 [1,7,0,10,6,12,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step326126 : Forces 13 101 13 [1,7,0,10,6,0,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231660 : Forces 13 101 12 [1,7,0,10,6,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step326123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326124⟩, True.intro⟩, True.intro⟩, step326125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231661 : Forces 13 101 12 [1,7,0,10,6,0,4,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151643 : Forces 13 101 11 [1,7,0,10,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231658⟩, True.intro⟩, True.intro⟩, step231659⟩, True.intro⟩, step231660⟩, True.intro⟩, step231661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231662 : Forces 13 101 12 [1,7,0,0,6,10,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step326127 : Forces 13 101 13 [1,7,11,0,6,10,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326128 : Forces 13 101 13 [1,7,11,12,6,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step326129 : Forces 13 101 13 [1,7,11,0,6,10,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step326130 : Forces 13 101 13 [1,7,11,0,6,10,4,0,9,12,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x132107162106),(1428,p 0x4c841c2908),(1429,p 0x84202908)] ?_
  decide +kernel

theorem step231663 : Forces 13 101 12 [1,7,11,0,6,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step326127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326129⟩, True.intro⟩, step326130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326131 : Forces 13 101 13 [1,7,0,11,6,10,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326132 : Forces 13 101 13 [1,7,12,11,6,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step326133 : Forces 13 101 13 [1,7,0,11,6,10,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step326134 : Forces 13 101 13 [1,7,0,11,6,10,4,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231664 : Forces 13 101 12 [1,7,0,11,6,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step326131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326133⟩, True.intro⟩, step326134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231665 : Forces 13 101 12 [1,7,0,0,6,10,4,11,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step231666 : Forces 13 101 12 [1,7,0,0,6,10,4,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step151644 : Forces 13 101 11 [1,7,0,0,6,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231663⟩, step231664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231665⟩, True.intro⟩, step231666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231667 : Forces 13 101 12 [1,7,0,0,6,0,4,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step231668 : Forces 13 101 12 [1,7,11,0,6,0,4,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step326135 : Forces 13 101 13 [1,7,0,11,6,0,4,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326136 : Forces 13 101 13 [1,7,12,11,6,0,4,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step392345 : Forces 13 101 14 [1,7,0,11,6,12,4,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392346 : Forces 13 101 14 [1,7,13,11,6,12,4,10,9,0,3,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step392347 : Forces 13 101 14 [1,7,0,11,6,12,4,10,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326137 : Forces 13 101 13 [1,7,0,11,6,12,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step392345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326138 : Forces 13 101 13 [1,7,0,11,6,0,4,10,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231669 : Forces 13 101 12 [1,7,0,11,6,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step326135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326136⟩, True.intro⟩, True.intro⟩, step326137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326139 : Forces 13 101 13 [1,7,0,0,6,11,4,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326140 : Forces 13 101 13 [1,7,12,0,6,11,4,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step392348 : Forces 13 101 14 [1,7,0,12,6,11,4,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392349 : Forces 13 101 14 [1,7,13,12,6,11,4,10,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step392350 : Forces 13 101 14 [1,7,0,12,6,11,4,10,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326141 : Forces 13 101 13 [1,7,0,12,6,11,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step392348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326142 : Forces 13 101 13 [1,7,0,0,6,11,4,10,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231670 : Forces 13 101 12 [1,7,0,0,6,11,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step326139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326140⟩, step326141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231671 : Forces 13 101 12 [1,7,0,0,6,0,4,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151645 : Forces 13 101 11 [1,7,0,0,6,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step231667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231668⟩, step231669⟩, True.intro⟩, step231670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231672 : Forces 13 101 12 [1,7,0,0,6,0,4,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231673 : Forces 13 101 12 [1,7,11,0,6,0,4,0,9,10,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step326143 : Forces 13 101 13 [1,7,0,11,6,0,4,0,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326144 : Forces 13 101 13 [1,7,12,11,6,0,4,0,9,10,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step326145 : Forces 13 101 13 [1,7,0,11,6,12,4,0,9,10,3,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step326146 : Forces 13 101 13 [1,7,0,11,6,0,4,12,9,10,3,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step231674 : Forces 13 101 12 [1,7,0,11,6,0,4,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step326143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326144⟩, True.intro⟩, True.intro⟩, step326145⟩, True.intro⟩, step326146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231675 : Forces 13 101 12 [1,7,0,0,6,11,4,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step231676 : Forces 13 101 12 [1,7,0,0,6,0,4,11,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step151646 : Forces 13 101 11 [1,7,0,0,6,0,4,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step231672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231673⟩, step231674⟩, True.intro⟩, step231675⟩, True.intro⟩, step231676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89033 : Forces 13 101 10 [1,7,0,0,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151642⟩, step151643⟩, True.intro⟩, step151644⟩, True.intro⟩, step151645⟩, True.intro⟩, step151646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151647 : Forces 13 101 11 [1,7,0,0,6,0,4,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231677 : Forces 13 101 12 [1,7,10,0,6,0,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step231678 : Forces 13 101 12 [1,7,10,11,6,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step231679 : Forces 13 101 12 [1,7,10,0,6,11,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step231680 : Forces 13 101 12 [1,7,10,0,6,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step231681 : Forces 13 101 12 [1,7,10,0,6,0,4,0,11,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step151648 : Forces 13 101 11 [1,7,10,0,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step231677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231678⟩, True.intro⟩, step231679⟩, True.intro⟩, step231680⟩, step231681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231682 : Forces 13 101 12 [1,7,0,10,6,0,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step392351 : Forces 13 101 14 [1,7,11,10,6,0,4,0,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step392352 : Forces 13 101 14 [1,7,11,10,6,13,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step392353 : Forces 13 101 14 [1,7,11,10,6,0,4,13,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step392354 : Forces 13 101 14 [1,7,11,10,6,0,4,0,13,9,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step326147 : Forces 13 101 13 [1,7,11,10,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step392351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392352⟩, True.intro⟩, step392353⟩, step392354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231683 : Forces 13 101 12 [1,7,11,10,6,0,4,0,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step326147
  decide +kernel

theorem step231684 : Forces 13 101 12 [1,7,0,10,6,11,4,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0xca2420e1c318818c2),(1,p 0xaa2420e1c318818c2),(2,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step231685 : Forces 13 101 12 [1,7,0,10,6,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step392355 : Forces 13 101 14 [1,7,0,10,6,0,4,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step392356 : Forces 13 101 14 [1,7,13,10,6,0,4,0,11,9,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step392357 : Forces 13 101 14 [1,7,0,10,6,13,4,0,11,9,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step442609 : Forces 13 101 16 [1,7,0,10,6,0,4,13,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442610 : Forces 13 101 16 [1,7,15,10,6,0,4,13,11,9,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step442611 : Forces 13 101 16 [1,7,0,10,6,15,4,13,11,9,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step427214 : Forces 13 101 15 [1,7,0,10,6,0,4,13,11,9,3,2] [] Required := by
  refine splitGap ?_ step442609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442610⟩, True.intro⟩, True.intro⟩, step442611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392358 : Forces 13 101 14 [1,7,0,10,6,0,4,13,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427214
  decide +kernel

theorem step326148 : Forces 13 101 13 [1,7,0,10,6,0,4,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step392355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392356⟩, True.intro⟩, True.intro⟩, step392357⟩, True.intro⟩, step392358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231686 : Forces 13 101 12 [1,7,0,10,6,0,4,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step326148
  decide +kernel

theorem step151649 : Forces 13 101 11 [1,7,0,10,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step231682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231683⟩, True.intro⟩, True.intro⟩, step231684⟩, True.intro⟩, step231685⟩, step231686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151650 : Forces 13 101 11 [1,7,0,0,6,10,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step151651 : Forces 13 101 11 [1,7,0,0,6,0,4,10,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step231687 : Forces 13 101 12 [1,7,0,0,6,0,4,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231688 : Forces 13 101 12 [1,7,11,0,6,0,4,0,10,9,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step392359 : Forces 13 101 14 [1,7,0,11,6,0,4,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step392360 : Forces 13 101 14 [1,7,13,11,6,0,4,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step392361 : Forces 13 101 14 [1,7,0,11,6,13,4,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step392362 : Forces 13 101 14 [1,7,0,11,6,0,4,13,10,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step326149 : Forces 13 101 13 [1,7,0,11,6,0,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step392359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392360⟩, True.intro⟩, True.intro⟩, step392361⟩, True.intro⟩, step392362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231689 : Forces 13 101 12 [1,7,0,11,6,0,4,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step326149
  decide +kernel

theorem step231690 : Forces 13 101 12 [1,7,0,0,6,11,4,0,10,9,3,2] [] Required := by
  refine priced 8 [(2,p 0x890838b1c318818c2),(2,p 0x1121071618c6)] ?_
  decide +kernel

theorem step231691 : Forces 13 101 12 [1,7,0,0,6,0,4,11,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151652 : Forces 13 101 11 [1,7,0,0,6,0,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step231687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231688⟩, step231689⟩, True.intro⟩, step231690⟩, True.intro⟩, step231691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89034 : Forces 13 101 10 [1,7,0,0,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step151647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151648⟩, step151649⟩, True.intro⟩, step151650⟩, True.intro⟩, step151651⟩, step151652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42879 : Forces 13 101 9 [1,7,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89029⟩, step89030⟩, True.intro⟩, step89031⟩, True.intro⟩, step89032⟩, step89033⟩, step89034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19262 : Forces 13 101 8 [1,7,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42879
  decide +kernel

end Pure13L101
