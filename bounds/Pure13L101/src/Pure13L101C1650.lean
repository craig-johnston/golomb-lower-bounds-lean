import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42815 : Forces 13 101 9 [1,0,6,0,0,0,4,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step151396 : Forces 13 101 11 [1,8,6,0,0,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step151397 : Forces 13 101 11 [1,8,6,10,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step325668 : Forces 13 101 13 [1,8,6,0,10,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step392123 : Forces 13 101 14 [1,8,6,12,10,0,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392124 : Forces 13 101 14 [1,8,6,12,10,13,4,7,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step448707 : Forces 13 101 17 [1,8,6,12,10,0,4,7,13,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step448708 : Forces 13 101 17 [1,8,6,12,10,16,4,7,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step448709 : Forces 13 101 17 [1,8,6,12,10,0,4,7,13,16,3,2] [] Required := by
  refine collision 1 5 7 10 36 ?_
  decide +kernel

theorem step442549 : Forces 13 101 16 [1,8,6,12,10,0,4,7,13,0,3,2] [] Required := by
  refine splitGap ?_ step448707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427100 : Forces 13 101 15 [1,8,6,12,10,0,4,7,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442549
  decide +kernel

theorem step392125 : Forces 13 101 14 [1,8,6,12,10,0,4,7,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427100
  decide +kernel

theorem step392126 : Forces 13 101 14 [1,8,6,12,10,0,4,7,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325669 : Forces 13 101 13 [1,8,6,12,10,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392124⟩, True.intro⟩, True.intro⟩, step392125⟩, step392126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325670 : Forces 13 101 13 [1,8,6,0,10,12,4,7,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step392127 : Forces 13 101 14 [1,8,6,0,10,0,4,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392128 : Forces 13 101 14 [1,8,6,13,10,0,4,7,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step392129 : Forces 13 101 14 [1,8,6,0,10,13,4,7,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step392130 : Forces 13 101 14 [1,8,6,0,10,0,4,7,12,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x1cc6122106)] ?_
  decide +kernel

theorem step325671 : Forces 13 101 13 [1,8,6,0,10,0,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step392127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392128⟩, True.intro⟩, step392129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325672 : Forces 13 101 13 [1,8,6,0,10,0,4,7,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step231344 : Forces 13 101 12 [1,8,6,0,10,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step325668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325669⟩, True.intro⟩, step325670⟩, True.intro⟩, True.intro⟩, step325671⟩, step325672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151398 : Forces 13 101 11 [1,8,6,0,10,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231344
  decide +kernel

theorem step151399 : Forces 13 101 11 [1,8,6,0,0,10,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step151400 : Forces 13 101 11 [1,8,6,0,0,0,4,7,10,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x2d4a1e5922106),(1,p 0x294a)] ?_
  decide +kernel

theorem step151401 : Forces 13 101 11 [1,8,6,0,0,0,4,7,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88846 : Forces 13 101 10 [1,8,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151397⟩, step151398⟩, step151399⟩, True.intro⟩, True.intro⟩, step151400⟩, step151401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42816 : Forces 13 101 9 [1,8,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88846
  decide +kernel

theorem step88847 : Forces 13 101 10 [1,0,6,8,0,0,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step88848 : Forces 13 101 10 [1,9,6,8,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32992940949c89a2948),(1,p 0x32992940949c8962948),(1,p 0x194c94a07962948),(1,p 0x2529162948)] ?_
  decide +kernel

theorem step151402 : Forces 13 101 11 [1,0,6,8,9,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151403 : Forces 13 101 11 [1,10,6,8,9,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151404 : Forces 13 101 11 [1,0,6,8,9,10,4,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151405 : Forces 13 101 11 [1,0,6,8,9,0,4,7,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step151406 : Forces 13 101 11 [1,0,6,8,9,0,4,7,0,10,3,2] [] Required := by
  refine priced 10000 [(221,p 0x64c4a0624e44831441881cc3162882),(441,p 0x64c4a0524e44831441881cc3162882),(220,p 0x64c4a0524e448314398818c3162882),(736,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step88849 : Forces 13 101 10 [1,0,6,8,9,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151404⟩, True.intro⟩, True.intro⟩, step151405⟩, step151406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151407 : Forces 13 101 11 [1,0,6,8,0,9,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151408 : Forces 13 101 11 [1,10,6,8,0,9,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151409 : Forces 13 101 11 [1,0,6,8,10,9,4,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151410 : Forces 13 101 11 [1,0,6,8,0,9,4,7,10,0,3,2] [] Required := by
  refine priced 9998 [(526,p 0xc98a48c520628e314626414820a31a3082),(1053,p 0x5a9414a50e1882),(263,p 0xa1082)] ?_
  decide +kernel

theorem step151411 : Forces 13 101 11 [1,0,6,8,0,9,4,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88850 : Forces 13 101 10 [1,0,6,8,0,9,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151408⟩, True.intro⟩, True.intro⟩, step151409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151410⟩, step151411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151412 : Forces 13 101 11 [1,0,6,8,0,0,4,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step151413 : Forces 13 101 11 [1,10,6,8,0,0,4,7,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step151414 : Forces 13 101 11 [1,0,6,8,10,0,4,7,9,0,3,2] [] Required := by
  refine priced 9998 [(185,p 0xc98a48c520628e4c9314498820c31e3882),(648,p 0xc98a48c520628e4c8314398818c3162882),(1297,p 0xa1082)] ?_
  decide +kernel

theorem step151415 : Forces 13 101 11 [1,0,6,8,0,10,4,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151416 : Forces 13 101 11 [1,0,6,8,0,0,4,7,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step88851 : Forces 13 101 10 [1,0,6,8,0,0,4,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step151412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151413⟩, True.intro⟩, True.intro⟩, step151414⟩, step151415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88852 : Forces 13 101 10 [1,0,6,8,0,0,4,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42817 : Forces 13 101 9 [1,0,6,8,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88848⟩, True.intro⟩, True.intro⟩, step88849⟩, step88850⟩, True.intro⟩, True.intro⟩, step88851⟩, step88852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88853 : Forces 13 101 10 [1,0,6,0,8,0,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step325673 : Forces 13 101 13 [1,9,6,0,8,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step392131 : Forces 13 101 14 [1,9,6,12,8,0,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392132 : Forces 13 101 14 [1,9,6,12,8,13,4,7,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a50)] ?_
  decide +kernel

theorem step392133 : Forces 13 101 14 [1,9,6,12,8,0,4,7,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step392134 : Forces 13 101 14 [1,9,6,12,8,0,4,7,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325674 : Forces 13 101 13 [1,9,6,12,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392132⟩, True.intro⟩, True.intro⟩, step392133⟩, step392134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325675 : Forces 13 101 13 [1,9,6,0,8,12,4,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step392135 : Forces 13 101 14 [1,9,6,0,8,0,4,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392136 : Forces 13 101 14 [1,9,6,13,8,0,4,7,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step427101 : Forces 13 101 15 [1,9,6,0,8,13,4,7,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450845 : Forces 13 101 19 [1,9,6,14,8,13,4,7,12,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450846 : Forces 13 101 19 [1,9,6,14,8,13,4,7,12,18,3,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step450388 : Forces 13 101 18 [1,9,6,14,8,13,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step450845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448710 : Forces 13 101 17 [1,9,6,14,8,13,4,7,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step450388
  decide +kernel

theorem step442550 : Forces 13 101 16 [1,9,6,14,8,13,4,7,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448710
  decide +kernel

theorem step427102 : Forces 13 101 15 [1,9,6,14,8,13,4,7,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step442550
  decide +kernel

theorem step427103 : Forces 13 101 15 [1,9,6,0,8,13,4,7,12,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392137 : Forces 13 101 14 [1,9,6,0,8,13,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step427101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392138 : Forces 13 101 14 [1,9,6,0,8,0,4,7,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325676 : Forces 13 101 13 [1,9,6,0,8,0,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step392135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392136⟩, True.intro⟩, step392137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325677 : Forces 13 101 13 [1,9,6,0,8,0,4,7,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231345 : Forces 13 101 12 [1,9,6,0,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step325673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325674⟩, True.intro⟩, step325675⟩, True.intro⟩, True.intro⟩, step325676⟩, step325677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151417 : Forces 13 101 11 [1,9,6,0,8,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231345
  decide +kernel

theorem step88854 : Forces 13 101 10 [1,9,6,0,8,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151417
  decide +kernel

theorem step151418 : Forces 13 101 11 [1,0,6,9,8,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151419 : Forces 13 101 11 [1,10,6,9,8,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151420 : Forces 13 101 11 [1,0,6,9,8,10,4,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151421 : Forces 13 101 11 [1,0,6,9,8,0,4,7,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step151422 : Forces 13 101 11 [1,0,6,9,8,0,4,7,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88855 : Forces 13 101 10 [1,0,6,9,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151420⟩, True.intro⟩, True.intro⟩, step151421⟩, step151422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88856 : Forces 13 101 10 [1,0,6,0,8,9,4,7,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step88857 : Forces 13 101 10 [1,0,6,0,8,0,4,7,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step151423 : Forces 13 101 11 [1,0,6,0,8,0,4,7,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step151424 : Forces 13 101 11 [1,10,6,0,8,0,4,7,0,9,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151425 : Forces 13 101 11 [1,0,6,10,8,0,4,7,0,9,3,2] [] Required := by
  refine priced 10002 [(682,p 0x64c4a0624e4c831441881cc3162882),(909,p 0x4a521cc60e1882),(227,p 0x25290e1882)] ?_
  decide +kernel

theorem step151426 : Forces 13 101 11 [1,0,6,0,8,10,4,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step151427 : Forces 13 101 11 [1,0,6,0,8,0,4,7,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step88858 : Forces 13 101 10 [1,0,6,0,8,0,4,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step151423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151424⟩, True.intro⟩, step151425⟩, True.intro⟩, step151426⟩, True.intro⟩, True.intro⟩, step151427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42818 : Forces 13 101 9 [1,0,6,0,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88854⟩, True.intro⟩, step88855⟩, True.intro⟩, step88856⟩, True.intro⟩, True.intro⟩, step88857⟩, step88858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88859 : Forces 13 101 10 [1,0,6,0,0,8,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step88860 : Forces 13 101 10 [1,9,6,0,0,8,4,7,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step151428 : Forces 13 101 11 [1,0,6,9,0,8,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151429 : Forces 13 101 11 [1,10,6,9,0,8,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151430 : Forces 13 101 11 [1,0,6,9,10,8,4,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step151431 : Forces 13 101 11 [1,0,6,9,0,8,4,7,10,0,3,2] [] Required := by
  refine priced 9998 [(526,p 0xc98a48c520628e314626414820a31a3082),(1053,p 0x5a9414a50e1882),(263,p 0xa1082)] ?_
  decide +kernel

theorem step151432 : Forces 13 101 11 [1,0,6,9,0,8,4,7,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88861 : Forces 13 101 10 [1,0,6,9,0,8,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151429⟩, True.intro⟩, True.intro⟩, step151430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151431⟩, step151432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88862 : Forces 13 101 10 [1,0,6,0,9,8,4,7,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step88863 : Forces 13 101 10 [1,0,6,0,0,8,4,7,9,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0x19314918a40c51c628c4d320831a3082),(1250,p 0x629434910830e1882),(416,p 0x10840a1082)] ?_
  decide +kernel

theorem step88864 : Forces 13 101 10 [1,0,6,0,0,8,4,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42819 : Forces 13 101 9 [1,0,6,0,0,8,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88860⟩, True.intro⟩, step88861⟩, step88862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88863⟩, step88864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88865 : Forces 13 101 10 [1,0,6,0,0,0,4,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step88866 : Forces 13 101 10 [1,9,6,0,0,0,4,7,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step88867 : Forces 13 101 10 [1,0,6,9,0,0,4,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step88868 : Forces 13 101 10 [1,0,6,0,9,0,4,7,8,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step88869 : Forces 13 101 10 [1,0,6,0,0,9,4,7,8,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0x19314918a40c51c628c4d320831a3082),(1250,p 0x629434910830e1882),(416,p 0x10840a1082)] ?_
  decide +kernel

theorem step88870 : Forces 13 101 10 [1,0,6,0,0,0,4,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step42820 : Forces 13 101 9 [1,0,6,0,0,0,4,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step88865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88866⟩, True.intro⟩, step88867⟩, step88868⟩, step88869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42821 : Forces 13 101 9 [1,0,6,0,0,0,4,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step19250 : Forces 13 101 8 [1,0,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42816⟩, True.intro⟩, step42817⟩, step42818⟩, step42819⟩, True.intro⟩, True.intro⟩, step42820⟩, step42821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42822 : Forces 13 101 9 [1,0,6,0,0,0,4,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step151433 : Forces 13 101 11 [1,8,6,0,0,0,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step231346 : Forces 13 101 12 [1,8,6,10,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325678 : Forces 13 101 13 [1,8,6,10,11,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325679 : Forces 13 101 13 [1,8,6,10,11,12,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step325680 : Forces 13 101 13 [1,8,6,10,11,0,4,12,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step325681 : Forces 13 101 13 [1,8,6,10,11,0,4,0,7,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step231347 : Forces 13 101 12 [1,8,6,10,11,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325679⟩, True.intro⟩, step325680⟩, True.intro⟩, step325681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231348 : Forces 13 101 12 [1,8,6,10,0,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step231349 : Forces 13 101 12 [1,8,6,10,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step231350 : Forces 13 101 12 [1,8,6,10,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151434 : Forces 13 101 11 [1,8,6,10,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231347⟩, step231348⟩, True.intro⟩, step231349⟩, True.intro⟩, step231350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231351 : Forces 13 101 12 [1,8,6,0,10,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325682 : Forces 13 101 13 [1,8,6,11,10,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325683 : Forces 13 101 13 [1,8,6,11,10,12,4,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step392139 : Forces 13 101 14 [1,8,6,11,10,0,4,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step392140 : Forces 13 101 14 [1,8,6,11,10,13,4,12,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step392141 : Forces 13 101 14 [1,8,6,11,10,0,4,12,7,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325684 : Forces 13 101 13 [1,8,6,11,10,0,4,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step392139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325685 : Forces 13 101 13 [1,8,6,11,10,0,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231352 : Forces 13 101 12 [1,8,6,11,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325683⟩, True.intro⟩, step325684⟩, True.intro⟩, step325685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231353 : Forces 13 101 12 [1,8,6,0,10,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step231354 : Forces 13 101 12 [1,8,6,0,10,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step231355 : Forces 13 101 12 [1,8,6,0,10,0,4,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151435 : Forces 13 101 11 [1,8,6,0,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231352⟩, True.intro⟩, step231353⟩, True.intro⟩, step231354⟩, True.intro⟩, step231355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151436 : Forces 13 101 11 [1,8,6,0,0,10,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step151437 : Forces 13 101 11 [1,8,6,0,0,0,4,10,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step151438 : Forces 13 101 11 [1,8,6,0,0,0,4,0,7,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88871 : Forces 13 101 10 [1,8,6,0,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151434⟩, step151435⟩, step151436⟩, True.intro⟩, step151437⟩, True.intro⟩, step151438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42823 : Forces 13 101 9 [1,8,6,0,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88871
  decide +kernel

theorem step88872 : Forces 13 101 10 [1,0,6,8,0,0,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step231356 : Forces 13 101 12 [1,9,6,8,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step231357 : Forces 13 101 12 [1,9,6,8,11,0,4,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step231358 : Forces 13 101 12 [1,9,6,8,0,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231359 : Forces 13 101 12 [1,9,6,8,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231360 : Forces 13 101 12 [1,9,6,8,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151439 : Forces 13 101 11 [1,9,6,8,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231357⟩, step231358⟩, True.intro⟩, step231359⟩, True.intro⟩, step231360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88873 : Forces 13 101 10 [1,9,6,8,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151439
  decide +kernel

theorem step151440 : Forces 13 101 11 [1,0,6,8,9,0,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step151441 : Forces 13 101 11 [1,10,6,8,9,0,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step151442 : Forces 13 101 11 [1,0,6,8,9,10,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151443 : Forces 13 101 11 [1,0,6,8,9,0,4,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step151444 : Forces 13 101 11 [1,0,6,8,9,0,4,0,7,10,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step88874 : Forces 13 101 10 [1,0,6,8,9,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151442⟩, True.intro⟩, step151443⟩, True.intro⟩, step151444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88875 : Forces 13 101 10 [1,0,6,8,0,9,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step151445 : Forces 13 101 11 [1,0,6,8,0,0,4,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step151446 : Forces 13 101 11 [1,10,6,8,0,0,4,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step151447 : Forces 13 101 11 [1,0,6,8,10,0,4,9,7,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151448 : Forces 13 101 11 [1,0,6,8,0,10,4,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151449 : Forces 13 101 11 [1,0,6,8,0,0,4,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88876 : Forces 13 101 10 [1,0,6,8,0,0,4,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step151445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151446⟩, True.intro⟩, True.intro⟩, step151447⟩, step151448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88877 : Forces 13 101 10 [1,0,6,8,0,0,4,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42824 : Forces 13 101 9 [1,0,6,8,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88873⟩, True.intro⟩, True.intro⟩, step88874⟩, step88875⟩, True.intro⟩, step88876⟩, True.intro⟩, step88877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88878 : Forces 13 101 10 [1,0,6,0,8,0,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step231361 : Forces 13 101 12 [1,9,6,0,8,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325686 : Forces 13 101 13 [1,9,6,11,8,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325687 : Forces 13 101 13 [1,9,6,11,8,12,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325688 : Forces 13 101 13 [1,9,6,11,8,0,4,12,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step325689 : Forces 13 101 13 [1,9,6,11,8,0,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231362 : Forces 13 101 12 [1,9,6,11,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325687⟩, True.intro⟩, step325688⟩, True.intro⟩, step325689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231363 : Forces 13 101 12 [1,9,6,0,8,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231364 : Forces 13 101 12 [1,9,6,0,8,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231365 : Forces 13 101 12 [1,9,6,0,8,0,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151450 : Forces 13 101 11 [1,9,6,0,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231362⟩, True.intro⟩, step231363⟩, True.intro⟩, step231364⟩, True.intro⟩, step231365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88879 : Forces 13 101 10 [1,9,6,0,8,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151450
  decide +kernel

theorem step151451 : Forces 13 101 11 [1,0,6,9,8,0,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step151452 : Forces 13 101 11 [1,10,6,9,8,0,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step151453 : Forces 13 101 11 [1,0,6,9,8,10,4,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151454 : Forces 13 101 11 [1,0,6,9,8,0,4,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step151455 : Forces 13 101 11 [1,0,6,9,8,0,4,0,7,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88880 : Forces 13 101 10 [1,0,6,9,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151453⟩, True.intro⟩, step151454⟩, True.intro⟩, step151455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151456 : Forces 13 101 11 [1,0,6,0,8,9,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151457 : Forces 13 101 11 [1,10,6,0,8,9,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step151458 : Forces 13 101 11 [1,0,6,10,8,9,4,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151459 : Forces 13 101 11 [1,0,6,0,8,9,4,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step151460 : Forces 13 101 11 [1,0,6,0,8,9,4,0,7,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88881 : Forces 13 101 10 [1,0,6,0,8,9,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151457⟩, True.intro⟩, step151458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151459⟩, True.intro⟩, step151460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151461 : Forces 13 101 11 [1,0,6,0,8,0,4,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step151462 : Forces 13 101 11 [1,10,6,0,8,0,4,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step151463 : Forces 13 101 11 [1,0,6,10,8,0,4,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step151464 : Forces 13 101 11 [1,0,6,0,8,10,4,9,7,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151465 : Forces 13 101 11 [1,0,6,0,8,0,4,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88882 : Forces 13 101 10 [1,0,6,0,8,0,4,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step151461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151462⟩, True.intro⟩, step151463⟩, True.intro⟩, step151464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88883 : Forces 13 101 10 [1,0,6,0,8,0,4,0,7,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42825 : Forces 13 101 9 [1,0,6,0,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88879⟩, True.intro⟩, step88880⟩, True.intro⟩, step88881⟩, True.intro⟩, step88882⟩, True.intro⟩, step88883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88884 : Forces 13 101 10 [1,0,6,0,0,8,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step231366 : Forces 13 101 12 [1,9,6,0,0,8,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392142 : Forces 13 101 14 [1,9,6,11,0,8,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step427104 : Forces 13 101 15 [1,9,6,11,13,8,4,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427105 : Forces 13 101 15 [1,9,6,11,13,8,4,14,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step427106 : Forces 13 101 15 [1,9,6,11,13,8,4,0,7,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step392143 : Forces 13 101 14 [1,9,6,11,13,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step427104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427105⟩, True.intro⟩, step427106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392144 : Forces 13 101 14 [1,9,6,11,0,8,4,13,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step392145 : Forces 13 101 14 [1,9,6,11,0,8,4,0,7,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325690 : Forces 13 101 13 [1,9,6,11,0,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392143⟩, True.intro⟩, True.intro⟩, step392144⟩, True.intro⟩, step392145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231367 : Forces 13 101 12 [1,9,6,11,0,8,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325690
  decide +kernel

theorem step392146 : Forces 13 101 14 [1,9,6,0,11,8,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392147 : Forces 13 101 14 [1,9,6,13,11,8,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step427107 : Forces 13 101 15 [1,9,6,0,11,8,4,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427108 : Forces 13 101 15 [1,9,6,14,11,8,4,13,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step427109 : Forces 13 101 15 [1,9,6,0,11,8,4,13,7,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392148 : Forces 13 101 14 [1,9,6,0,11,8,4,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step427107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392149 : Forces 13 101 14 [1,9,6,0,11,8,4,0,7,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325691 : Forces 13 101 13 [1,9,6,0,11,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392148⟩, True.intro⟩, step392149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231368 : Forces 13 101 12 [1,9,6,0,11,8,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325691
  decide +kernel

theorem step231369 : Forces 13 101 12 [1,9,6,0,0,8,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231370 : Forces 13 101 12 [1,9,6,0,0,8,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151466 : Forces 13 101 11 [1,9,6,0,0,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231367⟩, step231368⟩, True.intro⟩, True.intro⟩, step231369⟩, True.intro⟩, step231370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88885 : Forces 13 101 10 [1,9,6,0,0,8,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151466
  decide +kernel

theorem step88886 : Forces 13 101 10 [1,0,6,9,0,8,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step151467 : Forces 13 101 11 [1,0,6,0,9,8,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151468 : Forces 13 101 11 [1,10,6,0,9,8,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step151469 : Forces 13 101 11 [1,0,6,10,9,8,4,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151470 : Forces 13 101 11 [1,0,6,0,9,8,4,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step151471 : Forces 13 101 11 [1,0,6,0,9,8,4,0,7,10,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step88887 : Forces 13 101 10 [1,0,6,0,9,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151468⟩, True.intro⟩, step151469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151470⟩, True.intro⟩, step151471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151472 : Forces 13 101 11 [1,0,6,0,0,8,4,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step151473 : Forces 13 101 11 [1,10,6,0,0,8,4,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step151474 : Forces 13 101 11 [1,0,6,10,0,8,4,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step151475 : Forces 13 101 11 [1,0,6,0,10,8,4,9,7,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151476 : Forces 13 101 11 [1,0,6,0,0,8,4,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88888 : Forces 13 101 10 [1,0,6,0,0,8,4,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step151472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151473⟩, True.intro⟩, step151474⟩, step151475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88889 : Forces 13 101 10 [1,0,6,0,0,8,4,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42826 : Forces 13 101 9 [1,0,6,0,0,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88885⟩, True.intro⟩, step88886⟩, step88887⟩, True.intro⟩, True.intro⟩, step88888⟩, True.intro⟩, step88889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88890 : Forces 13 101 10 [1,0,6,0,0,0,4,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step88891 : Forces 13 101 10 [1,9,6,0,0,0,4,8,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step88892 : Forces 13 101 10 [1,0,6,9,0,0,4,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step151477 : Forces 13 101 11 [1,0,6,0,9,0,4,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step392150 : Forces 13 101 14 [1,10,6,0,9,0,4,8,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392151 : Forces 13 101 14 [1,10,6,13,9,0,4,8,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step392152 : Forces 13 101 14 [1,10,6,0,9,13,4,8,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step392153 : Forces 13 101 14 [1,10,6,0,9,0,4,8,7,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325692 : Forces 13 101 13 [1,10,6,0,9,0,4,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step392150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392151⟩, True.intro⟩, step392152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231371 : Forces 13 101 12 [1,10,6,0,9,0,4,8,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325692
  decide +kernel

theorem step151478 : Forces 13 101 11 [1,10,6,0,9,0,4,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231371
  decide +kernel

theorem step151479 : Forces 13 101 11 [1,0,6,10,9,0,4,8,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step151480 : Forces 13 101 11 [1,0,6,0,9,10,4,8,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step151481 : Forces 13 101 11 [1,0,6,0,9,0,4,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88893 : Forces 13 101 10 [1,0,6,0,9,0,4,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step151477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151478⟩, True.intro⟩, step151479⟩, True.intro⟩, step151480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88894 : Forces 13 101 10 [1,0,6,0,0,9,4,8,7,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x19314918a40c51c5a8c4d11c83162882),(833,p 0x5a9434910830e1882),(555,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step88895 : Forces 13 101 10 [1,0,6,0,0,0,4,8,7,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42827 : Forces 13 101 9 [1,0,6,0,0,0,4,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step88890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88891⟩, True.intro⟩, step88892⟩, step88893⟩, step88894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42828 : Forces 13 101 9 [1,0,6,0,0,0,4,0,7,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19251 : Forces 13 101 8 [1,0,6,0,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42823⟩, True.intro⟩, step42824⟩, step42825⟩, step42826⟩, True.intro⟩, step42827⟩, True.intro⟩, step42828⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
