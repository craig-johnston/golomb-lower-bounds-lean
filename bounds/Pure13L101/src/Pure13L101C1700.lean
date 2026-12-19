import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89879 : Forces 13 101 10 [1,7,0,0,0,0,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step233606 : Forces 13 101 12 [1,7,9,0,0,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step328629 : Forces 13 101 13 [1,7,9,11,0,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step394183 : Forces 13 101 14 [1,7,9,11,12,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394184 : Forces 13 101 14 [1,7,9,11,12,13,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step394185 : Forces 13 101 14 [1,7,9,11,12,0,6,4,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step394186 : Forces 13 101 14 [1,7,9,11,12,0,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step328630 : Forces 13 101 13 [1,7,9,11,12,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394184⟩, True.intro⟩, True.intro⟩, step394185⟩, step394186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394187 : Forces 13 101 14 [1,7,9,11,0,12,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step428295 : Forces 13 101 15 [1,7,9,11,13,12,6,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step428296 : Forces 13 101 15 [1,7,9,11,13,12,6,4,14,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step428297 : Forces 13 101 15 [1,7,9,11,13,12,6,4,0,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394188 : Forces 13 101 14 [1,7,9,11,13,12,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step428295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428296⟩, step428297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394189 : Forces 13 101 14 [1,7,9,11,0,12,6,4,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step394190 : Forces 13 101 14 [1,7,9,11,0,12,6,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step328631 : Forces 13 101 13 [1,7,9,11,0,12,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394189⟩, step394190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328632 : Forces 13 101 13 [1,7,9,11,0,0,6,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step328633 : Forces 13 101 13 [1,7,9,11,0,0,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233607 : Forces 13 101 12 [1,7,9,11,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328630⟩, step328631⟩, True.intro⟩, True.intro⟩, step328632⟩, step328633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328634 : Forces 13 101 13 [1,7,9,0,11,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step394191 : Forces 13 101 14 [1,7,9,12,11,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394192 : Forces 13 101 14 [1,7,9,12,11,13,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step394193 : Forces 13 101 14 [1,7,9,12,11,0,6,4,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step394194 : Forces 13 101 14 [1,7,9,12,11,0,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step328635 : Forces 13 101 13 [1,7,9,12,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394192⟩, True.intro⟩, True.intro⟩, step394193⟩, step394194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394195 : Forces 13 101 14 [1,7,9,0,11,12,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step394196 : Forces 13 101 14 [1,7,9,13,11,12,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step394197 : Forces 13 101 14 [1,7,9,0,11,12,6,4,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step394198 : Forces 13 101 14 [1,7,9,0,11,12,6,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step328636 : Forces 13 101 13 [1,7,9,0,11,12,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394197⟩, step394198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328637 : Forces 13 101 13 [1,7,9,0,11,0,6,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step328638 : Forces 13 101 13 [1,7,9,0,11,0,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233608 : Forces 13 101 12 [1,7,9,0,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328635⟩, True.intro⟩, step328636⟩, True.intro⟩, True.intro⟩, step328637⟩, step328638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233609 : Forces 13 101 12 [1,7,9,0,0,11,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step328639 : Forces 13 101 13 [1,7,9,0,0,0,6,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step328640 : Forces 13 101 13 [1,7,9,12,0,0,6,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step394199 : Forces 13 101 14 [1,7,9,0,12,0,6,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428298 : Forces 13 101 15 [1,7,9,13,12,0,6,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step450855 : Forces 13 101 19 [1,7,9,13,12,14,6,4,11,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450856 : Forces 13 101 19 [1,7,9,13,12,14,6,4,11,18,3,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step450427 : Forces 13 101 18 [1,7,9,13,12,14,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step450855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448858 : Forces 13 101 17 [1,7,9,13,12,14,6,4,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step450427
  decide +kernel

theorem step443000 : Forces 13 101 16 [1,7,9,13,12,14,6,4,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step448858
  decide +kernel

theorem step428299 : Forces 13 101 15 [1,7,9,13,12,14,6,4,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step443000
  decide +kernel

theorem step428300 : Forces 13 101 15 [1,7,9,13,12,0,6,4,11,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394200 : Forces 13 101 14 [1,7,9,13,12,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step428298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428301 : Forces 13 101 15 [1,7,9,0,12,13,6,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428302 : Forces 13 101 15 [1,7,9,14,12,13,6,4,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step428303 : Forces 13 101 15 [1,7,9,0,12,13,6,4,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394201 : Forces 13 101 14 [1,7,9,0,12,13,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step428301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394202 : Forces 13 101 14 [1,7,9,0,12,0,6,4,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step328641 : Forces 13 101 13 [1,7,9,0,12,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step394199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394200⟩, True.intro⟩, step394201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328642 : Forces 13 101 13 [1,7,9,0,0,12,6,4,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step328643 : Forces 13 101 13 [1,7,9,0,0,0,6,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233610 : Forces 13 101 12 [1,7,9,0,0,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328640⟩, step328641⟩, step328642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233611 : Forces 13 101 12 [1,7,9,0,0,0,6,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152808 : Forces 13 101 11 [1,7,9,0,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233607⟩, step233608⟩, step233609⟩, True.intro⟩, True.intro⟩, step233610⟩, step233611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89880 : Forces 13 101 10 [1,7,9,0,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152808
  decide +kernel

theorem step233612 : Forces 13 101 12 [1,7,0,9,0,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step328644 : Forces 13 101 13 [1,7,11,9,0,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step394203 : Forces 13 101 14 [1,7,11,9,12,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394204 : Forces 13 101 14 [1,7,11,9,12,13,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step428304 : Forces 13 101 15 [1,7,11,9,12,0,6,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428305 : Forces 13 101 15 [1,7,11,9,12,14,6,4,13,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step428306 : Forces 13 101 15 [1,7,11,9,12,0,6,4,13,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step394205 : Forces 13 101 14 [1,7,11,9,12,0,6,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step428304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394206 : Forces 13 101 14 [1,7,11,9,12,0,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328645 : Forces 13 101 13 [1,7,11,9,12,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394204⟩, True.intro⟩, True.intro⟩, step394205⟩, step394206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328646 : Forces 13 101 13 [1,7,11,9,0,12,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step394207 : Forces 13 101 14 [1,7,11,9,0,0,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step394208 : Forces 13 101 14 [1,7,11,9,13,0,6,4,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step394209 : Forces 13 101 14 [1,7,11,9,0,13,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394210 : Forces 13 101 14 [1,7,11,9,0,0,6,4,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328647 : Forces 13 101 13 [1,7,11,9,0,0,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394208⟩, step394209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394211 : Forces 13 101 14 [1,7,11,9,0,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step428307 : Forces 13 101 15 [1,7,11,9,13,0,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428308 : Forces 13 101 15 [1,7,11,9,13,14,6,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step428309 : Forces 13 101 15 [1,7,11,9,13,0,6,4,14,12,3,2] [] Required := by
  refine collision 2 5 7 11 33 ?_
  decide +kernel

theorem step394212 : Forces 13 101 14 [1,7,11,9,13,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428308⟩, True.intro⟩, True.intro⟩, step428309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394213 : Forces 13 101 14 [1,7,11,9,0,13,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394214 : Forces 13 101 14 [1,7,11,9,0,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328648 : Forces 13 101 13 [1,7,11,9,0,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394212⟩, step394213⟩, True.intro⟩, True.intro⟩, step394214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233613 : Forces 13 101 12 [1,7,11,9,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328645⟩, step328646⟩, True.intro⟩, True.intro⟩, step328647⟩, step328648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328649 : Forces 13 101 13 [1,7,0,9,11,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step328650 : Forces 13 101 13 [1,7,12,9,11,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394215 : Forces 13 101 14 [1,7,0,9,11,12,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step394216 : Forces 13 101 14 [1,7,13,9,11,12,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step394217 : Forces 13 101 14 [1,7,0,9,11,12,6,4,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step394218 : Forces 13 101 14 [1,7,0,9,11,12,6,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step328651 : Forces 13 101 13 [1,7,0,9,11,12,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394217⟩, step394218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394219 : Forces 13 101 14 [1,7,0,9,11,0,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step394220 : Forces 13 101 14 [1,7,13,9,11,0,6,4,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step428310 : Forces 13 101 15 [1,7,0,9,11,13,6,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428311 : Forces 13 101 15 [1,7,14,9,11,13,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step428312 : Forces 13 101 15 [1,7,0,9,11,13,6,4,12,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394221 : Forces 13 101 14 [1,7,0,9,11,13,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394222 : Forces 13 101 14 [1,7,0,9,11,0,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328652 : Forces 13 101 13 [1,7,0,9,11,0,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394220⟩, True.intro⟩, True.intro⟩, step394221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394223 : Forces 13 101 14 [1,7,0,9,11,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step394224 : Forces 13 101 14 [1,7,13,9,11,0,6,4,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step428313 : Forces 13 101 15 [1,7,0,9,11,13,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428314 : Forces 13 101 15 [1,7,14,9,11,13,6,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step428315 : Forces 13 101 15 [1,7,0,9,11,13,6,4,14,12,3,2] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step394225 : Forces 13 101 14 [1,7,0,9,11,13,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394226 : Forces 13 101 14 [1,7,0,9,11,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328653 : Forces 13 101 13 [1,7,0,9,11,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394224⟩, True.intro⟩, True.intro⟩, step394225⟩, True.intro⟩, True.intro⟩, step394226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233614 : Forces 13 101 12 [1,7,0,9,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328650⟩, True.intro⟩, True.intro⟩, step328651⟩, True.intro⟩, True.intro⟩, step328652⟩, step328653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328654 : Forces 13 101 13 [1,7,0,9,0,11,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step328655 : Forces 13 101 13 [1,7,12,9,0,11,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step328656 : Forces 13 101 13 [1,7,0,9,12,11,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step394227 : Forces 13 101 14 [1,7,0,9,0,11,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394228 : Forces 13 101 14 [1,7,13,9,0,11,6,4,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step394229 : Forces 13 101 14 [1,7,0,9,13,11,6,4,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step394230 : Forces 13 101 14 [1,7,0,9,0,11,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328657 : Forces 13 101 13 [1,7,0,9,0,11,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394228⟩, True.intro⟩, step394229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328658 : Forces 13 101 13 [1,7,0,9,0,11,6,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233615 : Forces 13 101 12 [1,7,0,9,0,11,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328655⟩, True.intro⟩, step328656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328657⟩, step328658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328659 : Forces 13 101 13 [1,7,0,9,0,0,6,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step328660 : Forces 13 101 13 [1,7,12,9,0,0,6,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step328661 : Forces 13 101 13 [1,7,0,9,12,0,6,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step394231 : Forces 13 101 14 [1,7,0,9,0,12,6,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394232 : Forces 13 101 14 [1,7,13,9,0,12,6,4,11,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step394233 : Forces 13 101 14 [1,7,0,9,13,12,6,4,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step394234 : Forces 13 101 14 [1,7,0,9,0,12,6,4,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step328662 : Forces 13 101 13 [1,7,0,9,0,12,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step394231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394232⟩, True.intro⟩, step394233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328663 : Forces 13 101 13 [1,7,0,9,0,0,6,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233616 : Forces 13 101 12 [1,7,0,9,0,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328660⟩, True.intro⟩, step328661⟩, step328662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328664 : Forces 13 101 13 [1,7,0,9,0,0,6,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step394235 : Forces 13 101 14 [1,7,12,9,0,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step443001 : Forces 13 101 16 [1,7,12,9,13,0,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443002 : Forces 13 101 16 [1,7,12,9,13,15,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step443003 : Forces 13 101 16 [1,7,12,9,13,0,6,4,15,11,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step428316 : Forces 13 101 15 [1,7,12,9,13,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443002⟩, True.intro⟩, True.intro⟩, step443003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394236 : Forces 13 101 14 [1,7,12,9,13,0,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428316
  decide +kernel

theorem step394237 : Forces 13 101 14 [1,7,12,9,0,13,6,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394238 : Forces 13 101 14 [1,7,12,9,0,0,6,4,13,11,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step328665 : Forces 13 101 13 [1,7,12,9,0,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394236⟩, step394237⟩, True.intro⟩, True.intro⟩, step394238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394239 : Forces 13 101 14 [1,7,0,9,12,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step394240 : Forces 13 101 14 [1,7,13,9,12,0,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step443004 : Forces 13 101 16 [1,7,0,9,12,13,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443005 : Forces 13 101 16 [1,7,15,9,12,13,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step443006 : Forces 13 101 16 [1,7,0,9,12,13,6,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step428317 : Forces 13 101 15 [1,7,0,9,12,13,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394241 : Forces 13 101 14 [1,7,0,9,12,13,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428317
  decide +kernel

theorem step394242 : Forces 13 101 14 [1,7,0,9,12,0,6,4,13,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step328666 : Forces 13 101 13 [1,7,0,9,12,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394240⟩, True.intro⟩, True.intro⟩, step394241⟩, True.intro⟩, True.intro⟩, step394242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394243 : Forces 13 101 14 [1,7,0,9,0,12,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step394244 : Forces 13 101 14 [1,7,13,9,0,12,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step394245 : Forces 13 101 14 [1,7,0,9,13,12,6,4,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step394246 : Forces 13 101 14 [1,7,0,9,0,12,6,4,13,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step328667 : Forces 13 101 13 [1,7,0,9,0,12,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394244⟩, True.intro⟩, step394245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328668 : Forces 13 101 13 [1,7,0,9,0,0,6,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233617 : Forces 13 101 12 [1,7,0,9,0,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328665⟩, True.intro⟩, step328666⟩, step328667⟩, True.intro⟩, True.intro⟩, step328668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152809 : Forces 13 101 11 [1,7,0,9,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233613⟩, True.intro⟩, step233614⟩, step233615⟩, True.intro⟩, True.intro⟩, step233616⟩, step233617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89881 : Forces 13 101 10 [1,7,0,9,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152809
  decide +kernel

theorem step233618 : Forces 13 101 12 [1,7,0,0,9,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step328669 : Forces 13 101 13 [1,7,11,0,9,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step394247 : Forces 13 101 14 [1,7,11,12,9,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394248 : Forces 13 101 14 [1,7,11,12,9,13,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step394249 : Forces 13 101 14 [1,7,11,12,9,0,6,4,13,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step394250 : Forces 13 101 14 [1,7,11,12,9,0,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328670 : Forces 13 101 13 [1,7,11,12,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394248⟩, True.intro⟩, True.intro⟩, step394249⟩, step394250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328671 : Forces 13 101 13 [1,7,11,0,9,12,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step394251 : Forces 13 101 14 [1,7,11,0,9,0,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394252 : Forces 13 101 14 [1,7,11,13,9,0,6,4,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step394253 : Forces 13 101 14 [1,7,11,0,9,13,6,4,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step394254 : Forces 13 101 14 [1,7,11,0,9,0,6,4,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328672 : Forces 13 101 13 [1,7,11,0,9,0,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394252⟩, True.intro⟩, step394253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394255 : Forces 13 101 14 [1,7,11,0,9,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step428318 : Forces 13 101 15 [1,7,11,13,9,0,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428319 : Forces 13 101 15 [1,7,11,13,9,14,6,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step428320 : Forces 13 101 15 [1,7,11,13,9,0,6,4,14,12,3,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step394256 : Forces 13 101 14 [1,7,11,13,9,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428319⟩, True.intro⟩, True.intro⟩, step428320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394257 : Forces 13 101 14 [1,7,11,0,9,13,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394258 : Forces 13 101 14 [1,7,11,0,9,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328673 : Forces 13 101 13 [1,7,11,0,9,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394256⟩, True.intro⟩, step394257⟩, True.intro⟩, True.intro⟩, step394258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233619 : Forces 13 101 12 [1,7,11,0,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328670⟩, True.intro⟩, step328671⟩, True.intro⟩, True.intro⟩, step328672⟩, step328673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328674 : Forces 13 101 13 [1,7,0,11,9,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step328675 : Forces 13 101 13 [1,7,12,11,9,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394259 : Forces 13 101 14 [1,7,0,11,9,12,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step394260 : Forces 13 101 14 [1,7,13,11,9,12,6,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step428321 : Forces 13 101 15 [1,7,0,11,9,12,6,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428322 : Forces 13 101 15 [1,7,14,11,9,12,6,4,13,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step428323 : Forces 13 101 15 [1,7,0,11,9,12,6,4,13,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step394261 : Forces 13 101 14 [1,7,0,11,9,12,6,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step428321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394262 : Forces 13 101 14 [1,7,0,11,9,12,6,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step328676 : Forces 13 101 13 [1,7,0,11,9,12,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394261⟩, step394262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394263 : Forces 13 101 14 [1,7,0,11,9,0,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step394264 : Forces 13 101 14 [1,7,13,11,9,0,6,4,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step394265 : Forces 13 101 14 [1,7,0,11,9,13,6,4,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step394266 : Forces 13 101 14 [1,7,0,11,9,0,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328677 : Forces 13 101 13 [1,7,0,11,9,0,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394264⟩, True.intro⟩, True.intro⟩, step394265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394267 : Forces 13 101 14 [1,7,0,11,9,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step394268 : Forces 13 101 14 [1,7,13,11,9,0,6,4,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step428324 : Forces 13 101 15 [1,7,0,11,9,13,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428325 : Forces 13 101 15 [1,7,14,11,9,13,6,4,0,12,3,2] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step428326 : Forces 13 101 15 [1,7,0,11,9,13,6,4,14,12,3,2] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step394269 : Forces 13 101 14 [1,7,0,11,9,13,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394270 : Forces 13 101 14 [1,7,0,11,9,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328678 : Forces 13 101 13 [1,7,0,11,9,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394268⟩, True.intro⟩, True.intro⟩, step394269⟩, True.intro⟩, True.intro⟩, step394270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233620 : Forces 13 101 12 [1,7,0,11,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328675⟩, True.intro⟩, True.intro⟩, step328676⟩, True.intro⟩, True.intro⟩, step328677⟩, step328678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328679 : Forces 13 101 13 [1,7,0,0,9,11,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step328680 : Forces 13 101 13 [1,7,12,0,9,11,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step328681 : Forces 13 101 13 [1,7,0,12,9,11,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step394271 : Forces 13 101 14 [1,7,0,0,9,11,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step394272 : Forces 13 101 14 [1,7,13,0,9,11,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step394273 : Forces 13 101 14 [1,7,0,13,9,11,6,4,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step394274 : Forces 13 101 14 [1,7,0,0,9,11,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328682 : Forces 13 101 13 [1,7,0,0,9,11,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394272⟩, step394273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328683 : Forces 13 101 13 [1,7,0,0,9,11,6,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233621 : Forces 13 101 12 [1,7,0,0,9,11,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328680⟩, step328681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328682⟩, step328683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328684 : Forces 13 101 13 [1,7,0,0,9,0,6,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step394275 : Forces 13 101 14 [1,7,12,0,9,0,6,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428327 : Forces 13 101 15 [1,7,12,13,9,0,6,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428328 : Forces 13 101 15 [1,7,12,13,9,14,6,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step428329 : Forces 13 101 15 [1,7,12,13,9,0,6,4,11,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step394276 : Forces 13 101 14 [1,7,12,13,9,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step428327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394277 : Forces 13 101 14 [1,7,12,0,9,13,6,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394278 : Forces 13 101 14 [1,7,12,0,9,0,6,4,11,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step328685 : Forces 13 101 13 [1,7,12,0,9,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step394275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394276⟩, True.intro⟩, step394277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328686 : Forces 13 101 13 [1,7,0,12,9,0,6,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step328687 : Forces 13 101 13 [1,7,0,0,9,12,6,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step328688 : Forces 13 101 13 [1,7,0,0,9,0,6,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233622 : Forces 13 101 12 [1,7,0,0,9,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328685⟩, step328686⟩, True.intro⟩, step328687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328689 : Forces 13 101 13 [1,7,0,0,9,0,6,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step394279 : Forces 13 101 14 [1,7,12,0,9,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step443007 : Forces 13 101 16 [1,7,12,13,9,0,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443008 : Forces 13 101 16 [1,7,12,13,9,15,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step443009 : Forces 13 101 16 [1,7,12,13,9,0,6,4,15,11,3,2] [] Required := by
  refine collision 0 4 7 11 33 ?_
  decide +kernel

theorem step428330 : Forces 13 101 15 [1,7,12,13,9,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443008⟩, True.intro⟩, True.intro⟩, step443009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394280 : Forces 13 101 14 [1,7,12,13,9,0,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428330
  decide +kernel

theorem step394281 : Forces 13 101 14 [1,7,12,0,9,13,6,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394282 : Forces 13 101 14 [1,7,12,0,9,0,6,4,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step328690 : Forces 13 101 13 [1,7,12,0,9,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394280⟩, True.intro⟩, step394281⟩, True.intro⟩, True.intro⟩, step394282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394283 : Forces 13 101 14 [1,7,0,12,9,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step394284 : Forces 13 101 14 [1,7,13,12,9,0,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step443010 : Forces 13 101 16 [1,7,0,12,9,13,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443011 : Forces 13 101 16 [1,7,15,12,9,13,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step443012 : Forces 13 101 16 [1,7,0,12,9,13,6,4,15,11,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step428331 : Forces 13 101 15 [1,7,0,12,9,13,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394285 : Forces 13 101 14 [1,7,0,12,9,13,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428331
  decide +kernel

theorem step394286 : Forces 13 101 14 [1,7,0,12,9,0,6,4,13,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step328691 : Forces 13 101 13 [1,7,0,12,9,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394284⟩, True.intro⟩, True.intro⟩, step394285⟩, True.intro⟩, True.intro⟩, step394286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394287 : Forces 13 101 14 [1,7,0,0,9,12,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step394288 : Forces 13 101 14 [1,7,13,0,9,12,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step394289 : Forces 13 101 14 [1,7,0,13,9,12,6,4,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step394290 : Forces 13 101 14 [1,7,0,0,9,12,6,4,13,11,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step328692 : Forces 13 101 13 [1,7,0,0,9,12,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394288⟩, step394289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328693 : Forces 13 101 13 [1,7,0,0,9,0,6,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233623 : Forces 13 101 12 [1,7,0,0,9,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328690⟩, step328691⟩, True.intro⟩, step328692⟩, True.intro⟩, True.intro⟩, step328693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152810 : Forces 13 101 11 [1,7,0,0,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233619⟩, step233620⟩, True.intro⟩, step233621⟩, True.intro⟩, True.intro⟩, step233622⟩, step233623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89882 : Forces 13 101 10 [1,7,0,0,9,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152810
  decide +kernel

theorem step233624 : Forces 13 101 12 [1,7,0,0,0,9,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step233625 : Forces 13 101 12 [1,7,11,0,0,9,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step328694 : Forces 13 101 13 [1,7,0,11,0,9,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step328695 : Forces 13 101 13 [1,7,12,11,0,9,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step394291 : Forces 13 101 14 [1,7,0,11,12,9,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step394292 : Forces 13 101 14 [1,7,13,11,12,9,6,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step394293 : Forces 13 101 14 [1,7,0,11,12,9,6,4,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step428332 : Forces 13 101 15 [1,7,0,11,12,9,6,4,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428333 : Forces 13 101 15 [1,7,14,11,12,9,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step428334 : Forces 13 101 15 [1,7,0,11,12,9,6,4,14,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step394294 : Forces 13 101 14 [1,7,0,11,12,9,6,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step428332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328696 : Forces 13 101 13 [1,7,0,11,12,9,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394293⟩, step394294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394295 : Forces 13 101 14 [1,7,0,11,0,9,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394296 : Forces 13 101 14 [1,7,13,11,0,9,6,4,12,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step394297 : Forces 13 101 14 [1,7,0,11,13,9,6,4,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step394298 : Forces 13 101 14 [1,7,0,11,0,9,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328697 : Forces 13 101 13 [1,7,0,11,0,9,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394296⟩, True.intro⟩, step394297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328698 : Forces 13 101 13 [1,7,0,11,0,9,6,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step233626 : Forces 13 101 12 [1,7,0,11,0,9,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328695⟩, True.intro⟩, step328696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328697⟩, step328698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328699 : Forces 13 101 13 [1,7,0,0,11,9,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step328700 : Forces 13 101 13 [1,7,12,0,11,9,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step394299 : Forces 13 101 14 [1,7,0,12,11,9,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step394300 : Forces 13 101 14 [1,7,13,12,11,9,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step394301 : Forces 13 101 14 [1,7,0,12,11,9,6,4,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step428335 : Forces 13 101 15 [1,7,0,12,11,9,6,4,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428336 : Forces 13 101 15 [1,7,14,12,11,9,6,4,0,13,3,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step428337 : Forces 13 101 15 [1,7,0,12,11,9,6,4,14,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step394302 : Forces 13 101 14 [1,7,0,12,11,9,6,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step428335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328701 : Forces 13 101 13 [1,7,0,12,11,9,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394301⟩, step394302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394303 : Forces 13 101 14 [1,7,0,0,11,9,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step394304 : Forces 13 101 14 [1,7,13,0,11,9,6,4,12,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step428338 : Forces 13 101 15 [1,7,0,13,11,9,6,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428339 : Forces 13 101 15 [1,7,14,13,11,9,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step428340 : Forces 13 101 15 [1,7,0,13,11,9,6,4,12,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step394305 : Forces 13 101 14 [1,7,0,13,11,9,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394306 : Forces 13 101 14 [1,7,0,0,11,9,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328702 : Forces 13 101 13 [1,7,0,0,11,9,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394304⟩, step394305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328703 : Forces 13 101 13 [1,7,0,0,11,9,6,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step233627 : Forces 13 101 12 [1,7,0,0,11,9,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328700⟩, step328701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328702⟩, step328703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233628 : Forces 13 101 12 [1,7,0,0,0,9,6,4,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step233629 : Forces 13 101 12 [1,7,0,0,0,9,6,4,0,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x264a5034b1c318818c2),(1,p 0x4c94a059218c6)] ?_
  decide +kernel

theorem step152811 : Forces 13 101 11 [1,7,0,0,0,9,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233625⟩, step233626⟩, step233627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233628⟩, step233629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89883 : Forces 13 101 10 [1,7,0,0,0,9,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152811
  decide +kernel

theorem step89884 : Forces 13 101 10 [1,7,0,0,0,0,6,4,9,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x326292314818a3934cf2c518828c2),(213,p 0x326292314816a39344d2c418820c2),(1489,p 0x1a59218c6),(426,p 0x18c61218c6),(213,p 0x1218c6),(638,p 0x18c6)] ?_
  decide +kernel

theorem step89885 : Forces 13 101 10 [1,7,0,0,0,0,6,4,0,9,3,2] [] Required := by
  refine priced 10005 [(556,p 0x19312818939144f2c518828c2),(555,p 0x94a479648e18c4),(2222,p 0x25291e59218c6),(556,p 0x94a459218c6),(1111,p 0x59218c6)] ?_
  decide +kernel

theorem step43217 : Forces 13 101 9 [1,7,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89880⟩, step89881⟩, step89882⟩, step89883⟩, True.intro⟩, True.intro⟩, step89884⟩, step89885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19335 : Forces 13 101 8 [1,7,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43217
  decide +kernel

end Pure13L101
