import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42959 : Forces 13 101 9 [1,0,7,0,0,0,4,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step231946 : Forces 13 101 12 [1,8,7,0,0,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step326547 : Forces 13 101 13 [1,8,7,11,0,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step392798 : Forces 13 101 14 [1,8,7,11,12,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392799 : Forces 13 101 14 [1,8,7,11,12,13,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step392800 : Forces 13 101 14 [1,8,7,11,12,0,4,6,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step392801 : Forces 13 101 14 [1,8,7,11,12,0,4,6,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326548 : Forces 13 101 13 [1,8,7,11,12,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392799⟩, True.intro⟩, True.intro⟩, step392800⟩, step392801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326549 : Forces 13 101 13 [1,8,7,11,0,12,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step326550 : Forces 13 101 13 [1,8,7,11,0,0,4,6,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326551 : Forces 13 101 13 [1,8,7,11,0,0,4,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231947 : Forces 13 101 12 [1,8,7,11,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326548⟩, step326549⟩, True.intro⟩, True.intro⟩, step326550⟩, step326551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326552 : Forces 13 101 13 [1,8,7,0,11,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step392802 : Forces 13 101 14 [1,8,7,12,11,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392803 : Forces 13 101 14 [1,8,7,12,11,13,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step392804 : Forces 13 101 14 [1,8,7,12,11,0,4,6,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step392805 : Forces 13 101 14 [1,8,7,12,11,0,4,6,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step326553 : Forces 13 101 13 [1,8,7,12,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392803⟩, True.intro⟩, True.intro⟩, step392804⟩, step392805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326554 : Forces 13 101 13 [1,8,7,0,11,12,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step392806 : Forces 13 101 14 [1,8,7,0,11,0,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427450 : Forces 13 101 15 [1,8,7,13,11,0,4,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427451 : Forces 13 101 15 [1,8,7,13,11,14,4,6,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step427452 : Forces 13 101 15 [1,8,7,13,11,0,4,6,12,14,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step392807 : Forces 13 101 14 [1,8,7,13,11,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step427450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427453 : Forces 13 101 15 [1,8,7,0,11,13,4,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450983 : Forces 13 101 20 [1,8,7,14,11,13,4,6,12,0,3,2] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450984 : Forces 13 101 20 [1,8,7,14,11,13,4,6,12,19,3,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step450850 : Forces 13 101 19 [1,8,7,14,11,13,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step450983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450399 : Forces 13 101 18 [1,8,7,14,11,13,4,6,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step450850
  decide +kernel

theorem step448742 : Forces 13 101 17 [1,8,7,14,11,13,4,6,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step450399
  decide +kernel

theorem step442672 : Forces 13 101 16 [1,8,7,14,11,13,4,6,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448742
  decide +kernel

theorem step427454 : Forces 13 101 15 [1,8,7,14,11,13,4,6,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step442672
  decide +kernel

theorem step427455 : Forces 13 101 15 [1,8,7,0,11,13,4,6,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step392808 : Forces 13 101 14 [1,8,7,0,11,13,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step427453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392809 : Forces 13 101 14 [1,8,7,0,11,0,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326555 : Forces 13 101 13 [1,8,7,0,11,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392807⟩, True.intro⟩, step392808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326556 : Forces 13 101 13 [1,8,7,0,11,0,4,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231948 : Forces 13 101 12 [1,8,7,0,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326553⟩, True.intro⟩, step326554⟩, True.intro⟩, True.intro⟩, step326555⟩, step326556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231949 : Forces 13 101 12 [1,8,7,0,0,11,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step326557 : Forces 13 101 13 [1,8,7,0,0,0,4,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step326558 : Forces 13 101 13 [1,8,7,12,0,0,4,6,11,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x314a1e294a),(1,p 0x294a1e294a)] ?_
  decide +kernel

theorem step392810 : Forces 13 101 14 [1,8,7,0,12,0,4,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427456 : Forces 13 101 15 [1,8,7,13,12,0,4,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step450985 : Forces 13 101 20 [1,8,7,13,12,14,4,6,11,0,3,2] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450986 : Forces 13 101 20 [1,8,7,13,12,14,4,6,11,19,3,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step450851 : Forces 13 101 19 [1,8,7,13,12,14,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step450985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450400 : Forces 13 101 18 [1,8,7,13,12,14,4,6,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step450851
  decide +kernel

theorem step448743 : Forces 13 101 17 [1,8,7,13,12,14,4,6,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step450400
  decide +kernel

theorem step442673 : Forces 13 101 16 [1,8,7,13,12,14,4,6,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448743
  decide +kernel

theorem step427457 : Forces 13 101 15 [1,8,7,13,12,14,4,6,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step442673
  decide +kernel

theorem step427458 : Forces 13 101 15 [1,8,7,13,12,0,4,6,11,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step392811 : Forces 13 101 14 [1,8,7,13,12,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step427456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392812 : Forces 13 101 14 [1,8,7,0,12,13,4,6,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step392813 : Forces 13 101 14 [1,8,7,0,12,0,4,6,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step326559 : Forces 13 101 13 [1,8,7,0,12,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step392810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392811⟩, True.intro⟩, step392812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326560 : Forces 13 101 13 [1,8,7,0,0,12,4,6,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step326561 : Forces 13 101 13 [1,8,7,0,0,0,4,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231950 : Forces 13 101 12 [1,8,7,0,0,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step326557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326558⟩, step326559⟩, step326560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231951 : Forces 13 101 12 [1,8,7,0,0,0,4,6,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151808 : Forces 13 101 11 [1,8,7,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231947⟩, step231948⟩, step231949⟩, True.intro⟩, True.intro⟩, step231950⟩, step231951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89233 : Forces 13 101 10 [1,8,7,0,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151808
  decide +kernel

theorem step42960 : Forces 13 101 9 [1,8,7,0,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89233
  decide +kernel

theorem step89234 : Forces 13 101 10 [1,0,7,8,0,0,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89235 : Forces 13 101 10 [1,9,7,8,0,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step231952 : Forces 13 101 12 [1,0,7,8,9,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step392814 : Forces 13 101 14 [1,11,7,8,9,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392815 : Forces 13 101 14 [1,11,7,8,9,13,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step392816 : Forces 13 101 14 [1,11,7,8,9,0,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392817 : Forces 13 101 14 [1,11,7,8,9,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326562 : Forces 13 101 13 [1,11,7,8,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392815⟩, True.intro⟩, True.intro⟩, step392816⟩, step392817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231953 : Forces 13 101 12 [1,11,7,8,9,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326562
  decide +kernel

theorem step231954 : Forces 13 101 12 [1,0,7,8,9,11,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step231955 : Forces 13 101 12 [1,0,7,8,9,0,4,6,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step231956 : Forces 13 101 12 [1,0,7,8,9,0,4,6,0,11,3,2] [] Required := by
  refine priced 5001 [(341,p 0x64c4a0624e4c831441881cc3162882),(341,p 0x4a521cc60e1882),(227,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step151809 : Forces 13 101 11 [1,0,7,8,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231954⟩, True.intro⟩, True.intro⟩, step231955⟩, step231956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89236 : Forces 13 101 10 [1,0,7,8,9,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151809
  decide +kernel

theorem step231957 : Forces 13 101 12 [1,0,7,8,0,9,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step231958 : Forces 13 101 12 [1,11,7,8,0,9,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step231959 : Forces 13 101 12 [1,0,7,8,11,9,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step231960 : Forces 13 101 12 [1,0,7,8,0,9,4,6,11,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520628e2d462641481ca3162882),(2143,p 0xa1082)] ?_
  decide +kernel

theorem step231961 : Forces 13 101 12 [1,0,7,8,0,9,4,6,0,11,3,2] [] Required := by
  refine priced 40 [(2,p 0x64c4a0624e29262241481ca3162882),(1,p 0x12948d14a40a1082),(11,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step151810 : Forces 13 101 11 [1,0,7,8,0,9,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231958⟩, True.intro⟩, True.intro⟩, step231959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231960⟩, step231961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89237 : Forces 13 101 10 [1,0,7,8,0,9,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151810
  decide +kernel

theorem step89238 : Forces 13 101 10 [1,0,7,8,0,0,4,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step89239 : Forces 13 101 10 [1,0,7,8,0,0,4,6,0,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0xc98940c49c9a239481ca3162882),(715,p 0x12948f14a50e1882),(714,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step42961 : Forces 13 101 9 [1,0,7,8,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89235⟩, True.intro⟩, True.intro⟩, step89236⟩, step89237⟩, True.intro⟩, True.intro⟩, step89238⟩, step89239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89240 : Forces 13 101 10 [1,0,7,0,8,0,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step89241 : Forces 13 101 10 [1,9,7,0,8,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step231962 : Forces 13 101 12 [1,0,7,9,8,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step392818 : Forces 13 101 14 [1,11,7,9,8,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392819 : Forces 13 101 14 [1,11,7,9,8,13,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step392820 : Forces 13 101 14 [1,11,7,9,8,0,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392821 : Forces 13 101 14 [1,11,7,9,8,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326563 : Forces 13 101 13 [1,11,7,9,8,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392819⟩, True.intro⟩, True.intro⟩, step392820⟩, step392821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231963 : Forces 13 101 12 [1,11,7,9,8,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326563
  decide +kernel

theorem step231964 : Forces 13 101 12 [1,0,7,9,8,11,4,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step231965 : Forces 13 101 12 [1,0,7,9,8,0,4,6,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step231966 : Forces 13 101 12 [1,0,7,9,8,0,4,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151811 : Forces 13 101 11 [1,0,7,9,8,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231964⟩, True.intro⟩, True.intro⟩, step231965⟩, step231966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89242 : Forces 13 101 10 [1,0,7,9,8,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151811
  decide +kernel

theorem step89243 : Forces 13 101 10 [1,0,7,0,8,9,4,6,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step89244 : Forces 13 101 10 [1,0,7,0,8,0,4,6,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step231967 : Forces 13 101 12 [1,0,7,0,8,0,4,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step231968 : Forces 13 101 12 [1,11,7,0,8,0,4,6,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step231969 : Forces 13 101 12 [1,0,7,11,8,0,4,6,0,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step231970 : Forces 13 101 12 [1,0,7,0,8,11,4,6,0,9,3,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step231971 : Forces 13 101 12 [1,0,7,0,8,0,4,6,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step151812 : Forces 13 101 11 [1,0,7,0,8,0,4,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step231967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231968⟩, True.intro⟩, step231969⟩, True.intro⟩, step231970⟩, True.intro⟩, True.intro⟩, step231971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89245 : Forces 13 101 10 [1,0,7,0,8,0,4,6,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step151812
  decide +kernel

theorem step42962 : Forces 13 101 9 [1,0,7,0,8,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89241⟩, True.intro⟩, step89242⟩, True.intro⟩, step89243⟩, True.intro⟩, True.intro⟩, step89244⟩, step89245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42963 : Forces 13 101 9 [1,0,7,0,0,8,4,6,0,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(667,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step42964 : Forces 13 101 9 [1,0,7,0,0,0,4,6,8,0,3,2] [] Required := by
  refine priced 10004 [(695,p 0x326292314818a3934cf1883162882),(33,p 0x326292314818a39344f1483162882),(34,p 0x326292314816a39344d1483122082),(894,p 0x14a50f2c910830e1882),(198,p 0x14a50a1082)] ?_
  decide +kernel

theorem step42965 : Forces 13 101 9 [1,0,7,0,0,0,4,6,0,8,3,2] [] Required := by
  refine priced 10000 [(577,p 0x19312818939344f1883162882),(192,p 0x19312818939344f1483122082),(385,p 0x3cb10840a1082),(1731,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step19279 : Forces 13 101 8 [1,0,7,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42960⟩, True.intro⟩, step42961⟩, step42962⟩, step42963⟩, True.intro⟩, True.intro⟩, step42964⟩, step42965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42966 : Forces 13 101 9 [1,0,0,7,0,0,4,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step231972 : Forces 13 101 12 [1,8,0,7,0,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step326564 : Forces 13 101 13 [1,8,11,7,0,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step326565 : Forces 13 101 13 [1,8,11,7,12,0,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step392822 : Forces 13 101 14 [1,8,11,7,0,12,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step392823 : Forces 13 101 14 [1,8,11,7,13,12,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392824 : Forces 13 101 14 [1,8,11,7,0,12,4,6,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step392825 : Forces 13 101 14 [1,8,11,7,0,12,4,6,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326566 : Forces 13 101 13 [1,8,11,7,0,12,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392824⟩, step392825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326567 : Forces 13 101 13 [1,8,11,7,0,0,4,6,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step392826 : Forces 13 101 14 [1,8,11,7,0,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step392827 : Forces 13 101 14 [1,8,11,7,13,0,4,6,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392828 : Forces 13 101 14 [1,8,11,7,0,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392829 : Forces 13 101 14 [1,8,11,7,0,0,4,6,13,12,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step326568 : Forces 13 101 13 [1,8,11,7,0,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392827⟩, step392828⟩, True.intro⟩, True.intro⟩, step392829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231973 : Forces 13 101 12 [1,8,11,7,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326565⟩, step326566⟩, True.intro⟩, True.intro⟩, step326567⟩, step326568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326569 : Forces 13 101 13 [1,8,0,7,11,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392830 : Forces 13 101 14 [1,8,12,7,11,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392831 : Forces 13 101 14 [1,8,12,7,11,13,4,6,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step392832 : Forces 13 101 14 [1,8,12,7,11,0,4,6,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step392833 : Forces 13 101 14 [1,8,12,7,11,0,4,6,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326570 : Forces 13 101 13 [1,8,12,7,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392831⟩, True.intro⟩, True.intro⟩, step392832⟩, step392833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392834 : Forces 13 101 14 [1,8,0,7,11,12,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392835 : Forces 13 101 14 [1,8,13,7,11,12,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step392836 : Forces 13 101 14 [1,8,0,7,11,12,4,6,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step392837 : Forces 13 101 14 [1,8,0,7,11,12,4,6,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326571 : Forces 13 101 13 [1,8,0,7,11,12,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392836⟩, step392837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326572 : Forces 13 101 13 [1,8,0,7,11,0,4,6,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step392838 : Forces 13 101 14 [1,8,0,7,11,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step427459 : Forces 13 101 15 [1,8,13,7,11,0,4,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427460 : Forces 13 101 15 [1,8,13,7,11,14,4,6,0,12,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step427461 : Forces 13 101 15 [1,8,13,7,11,0,4,6,14,12,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step392839 : Forces 13 101 14 [1,8,13,7,11,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step427459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427460⟩, True.intro⟩, True.intro⟩, step427461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392840 : Forces 13 101 14 [1,8,0,7,11,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392841 : Forces 13 101 14 [1,8,0,7,11,0,4,6,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step326573 : Forces 13 101 13 [1,8,0,7,11,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392839⟩, True.intro⟩, True.intro⟩, step392840⟩, True.intro⟩, True.intro⟩, step392841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231974 : Forces 13 101 12 [1,8,0,7,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326570⟩, True.intro⟩, True.intro⟩, step326571⟩, True.intro⟩, True.intro⟩, step326572⟩, step326573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326574 : Forces 13 101 13 [1,8,0,7,0,11,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step326575 : Forces 13 101 13 [1,8,12,7,0,11,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392842 : Forces 13 101 14 [1,8,0,7,12,11,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392843 : Forces 13 101 14 [1,8,13,7,12,11,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step392844 : Forces 13 101 14 [1,8,0,7,12,11,4,6,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step427462 : Forces 13 101 15 [1,8,0,7,12,11,4,6,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427463 : Forces 13 101 15 [1,8,14,7,12,11,4,6,0,13,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step427464 : Forces 13 101 15 [1,8,0,7,12,11,4,6,14,13,3,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step392845 : Forces 13 101 14 [1,8,0,7,12,11,4,6,0,13,3,2] [] Required := by
  refine splitGap ?_ step427462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326576 : Forces 13 101 13 [1,8,0,7,12,11,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392844⟩, step392845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392846 : Forces 13 101 14 [1,8,0,7,0,11,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392847 : Forces 13 101 14 [1,8,13,7,0,11,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step427465 : Forces 13 101 15 [1,8,0,7,13,11,4,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427466 : Forces 13 101 15 [1,8,14,7,13,11,4,6,12,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step427467 : Forces 13 101 15 [1,8,0,7,13,11,4,6,12,14,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step392848 : Forces 13 101 14 [1,8,0,7,13,11,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step427465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392849 : Forces 13 101 14 [1,8,0,7,0,11,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326577 : Forces 13 101 13 [1,8,0,7,0,11,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392847⟩, True.intro⟩, step392848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326578 : Forces 13 101 13 [1,8,0,7,0,11,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231975 : Forces 13 101 12 [1,8,0,7,0,11,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326575⟩, True.intro⟩, step326576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326577⟩, step326578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326579 : Forces 13 101 13 [1,8,0,7,0,0,4,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step326580 : Forces 13 101 13 [1,8,12,7,0,0,4,6,11,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step392850 : Forces 13 101 14 [1,8,0,7,12,0,4,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step392851 : Forces 13 101 14 [1,8,13,7,12,0,4,6,11,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step392852 : Forces 13 101 14 [1,8,0,7,12,13,4,6,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step392853 : Forces 13 101 14 [1,8,0,7,12,0,4,6,11,13,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step326581 : Forces 13 101 13 [1,8,0,7,12,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step392850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392851⟩, True.intro⟩, True.intro⟩, step392852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392854 : Forces 13 101 14 [1,8,0,7,0,12,4,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392855 : Forces 13 101 14 [1,8,13,7,0,12,4,6,11,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step427468 : Forces 13 101 15 [1,8,0,7,13,12,4,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427469 : Forces 13 101 15 [1,8,14,7,13,12,4,6,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step427470 : Forces 13 101 15 [1,8,0,7,13,12,4,6,11,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step392856 : Forces 13 101 14 [1,8,0,7,13,12,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step427468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392857 : Forces 13 101 14 [1,8,0,7,0,12,4,6,11,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step326582 : Forces 13 101 13 [1,8,0,7,0,12,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step392854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392855⟩, True.intro⟩, step392856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326583 : Forces 13 101 13 [1,8,0,7,0,0,4,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231976 : Forces 13 101 12 [1,8,0,7,0,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step326579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326580⟩, True.intro⟩, step326581⟩, step326582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326584 : Forces 13 101 13 [1,8,0,7,0,0,4,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step392858 : Forces 13 101 14 [1,8,12,7,0,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step392859 : Forces 13 101 14 [1,8,12,7,13,0,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step442674 : Forces 13 101 16 [1,8,12,7,0,13,4,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442675 : Forces 13 101 16 [1,8,12,7,15,13,4,6,0,11,3,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step442676 : Forces 13 101 16 [1,8,12,7,0,13,4,6,15,11,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step427471 : Forces 13 101 15 [1,8,12,7,0,13,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392860 : Forces 13 101 14 [1,8,12,7,0,13,4,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427471
  decide +kernel

theorem step392861 : Forces 13 101 14 [1,8,12,7,0,0,4,6,13,11,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step326585 : Forces 13 101 13 [1,8,12,7,0,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392859⟩, step392860⟩, True.intro⟩, True.intro⟩, step392861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392862 : Forces 13 101 14 [1,8,0,7,12,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step442677 : Forces 13 101 16 [1,8,13,7,12,0,4,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442678 : Forces 13 101 16 [1,8,13,7,12,15,4,6,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step442679 : Forces 13 101 16 [1,8,13,7,12,0,4,6,15,11,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step427472 : Forces 13 101 15 [1,8,13,7,12,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442678⟩, True.intro⟩, True.intro⟩, step442679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392863 : Forces 13 101 14 [1,8,13,7,12,0,4,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427472
  decide +kernel

theorem step442680 : Forces 13 101 16 [1,8,0,7,12,13,4,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442681 : Forces 13 101 16 [1,8,15,7,12,13,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step442682 : Forces 13 101 16 [1,8,0,7,12,13,4,6,15,11,3,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step427473 : Forces 13 101 15 [1,8,0,7,12,13,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392864 : Forces 13 101 14 [1,8,0,7,12,13,4,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427473
  decide +kernel

theorem step392865 : Forces 13 101 14 [1,8,0,7,12,0,4,6,13,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step326586 : Forces 13 101 13 [1,8,0,7,12,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392863⟩, True.intro⟩, True.intro⟩, step392864⟩, True.intro⟩, True.intro⟩, step392865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326587 : Forces 13 101 13 [1,8,0,7,0,12,4,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326588 : Forces 13 101 13 [1,8,0,7,0,0,4,6,12,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step231977 : Forces 13 101 12 [1,8,0,7,0,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step326584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326585⟩, True.intro⟩, step326586⟩, step326587⟩, True.intro⟩, True.intro⟩, step326588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151813 : Forces 13 101 11 [1,8,0,7,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231973⟩, True.intro⟩, step231974⟩, step231975⟩, True.intro⟩, True.intro⟩, step231976⟩, step231977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89246 : Forces 13 101 10 [1,8,0,7,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151813
  decide +kernel

theorem step42967 : Forces 13 101 9 [1,8,0,7,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89246
  decide +kernel

theorem step89247 : Forces 13 101 10 [1,0,8,7,0,0,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89248 : Forces 13 101 10 [1,9,8,7,0,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step231978 : Forces 13 101 12 [1,0,8,7,9,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step392866 : Forces 13 101 14 [1,11,8,7,9,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392867 : Forces 13 101 14 [1,11,8,7,9,13,4,6,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step392868 : Forces 13 101 14 [1,11,8,7,9,0,4,6,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step392869 : Forces 13 101 14 [1,11,8,7,9,0,4,6,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step326589 : Forces 13 101 13 [1,11,8,7,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392867⟩, True.intro⟩, True.intro⟩, step392868⟩, step392869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231979 : Forces 13 101 12 [1,11,8,7,9,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326589
  decide +kernel

theorem step231980 : Forces 13 101 12 [1,0,8,7,9,11,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step231981 : Forces 13 101 12 [1,0,8,7,9,0,4,6,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c8314418818c3162882)] ?_
  decide +kernel

theorem step231982 : Forces 13 101 12 [1,0,8,7,9,0,4,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151814 : Forces 13 101 11 [1,0,8,7,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231980⟩, True.intro⟩, True.intro⟩, step231981⟩, step231982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89249 : Forces 13 101 10 [1,0,8,7,9,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151814
  decide +kernel

theorem step231983 : Forces 13 101 12 [1,0,8,7,0,9,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step231984 : Forces 13 101 12 [1,11,8,7,0,9,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step231985 : Forces 13 101 12 [1,0,8,7,11,9,4,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step231986 : Forces 13 101 12 [1,0,8,7,0,9,4,6,11,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520628e2d462641481ca3162882),(2143,p 0xa1082)] ?_
  decide +kernel

theorem step231987 : Forces 13 101 12 [1,0,8,7,0,9,4,6,0,11,3,2] [] Required := by
  refine priced 40 [(2,p 0x64c4a0624e29262241481ca3162882),(1,p 0x12948d14a40a1082),(11,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step151815 : Forces 13 101 11 [1,0,8,7,0,9,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231984⟩, True.intro⟩, True.intro⟩, step231985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231986⟩, step231987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89250 : Forces 13 101 10 [1,0,8,7,0,9,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151815
  decide +kernel

theorem step89251 : Forces 13 101 10 [1,0,8,7,0,0,4,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step89252 : Forces 13 101 10 [1,0,8,7,0,0,4,6,0,9,3,2] [] Required := by
  refine priced 10005 [(556,p 0xc98940c49c9a241481ca3162882),(1111,p 0x264a503cb14a40e1882),(555,p 0x12948f14a50a1082)] ?_
  decide +kernel

theorem step42968 : Forces 13 101 9 [1,0,8,7,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89248⟩, True.intro⟩, True.intro⟩, step89249⟩, step89250⟩, True.intro⟩, True.intro⟩, step89251⟩, step89252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89253 : Forces 13 101 10 [1,0,0,7,8,0,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step89254 : Forces 13 101 10 [1,9,0,7,8,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step231988 : Forces 13 101 12 [1,0,9,7,8,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step392870 : Forces 13 101 14 [1,11,9,7,8,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392871 : Forces 13 101 14 [1,11,9,7,8,13,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step392872 : Forces 13 101 14 [1,11,9,7,8,0,4,6,13,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0x19314918a40c51c99262883103986),(435,p 0x19314918a40c51c99062883103186),(218,p 0x19314918a40a51c99062883103186)] ?_
  decide +kernel

theorem step392873 : Forces 13 101 14 [1,11,9,7,8,0,4,6,0,13,3,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step326590 : Forces 13 101 13 [1,11,9,7,8,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392871⟩, True.intro⟩, True.intro⟩, step392872⟩, step392873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231989 : Forces 13 101 12 [1,11,9,7,8,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326590
  decide +kernel

theorem step231990 : Forces 13 101 12 [1,0,9,7,8,11,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step231991 : Forces 13 101 12 [1,0,9,7,8,0,4,6,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c8314418818c3162882)] ?_
  decide +kernel

theorem step231992 : Forces 13 101 12 [1,0,9,7,8,0,4,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151816 : Forces 13 101 11 [1,0,9,7,8,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231990⟩, True.intro⟩, True.intro⟩, step231991⟩, step231992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89255 : Forces 13 101 10 [1,0,9,7,8,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151816
  decide +kernel

theorem step89256 : Forces 13 101 10 [1,0,0,7,8,9,4,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89257 : Forces 13 101 10 [1,0,0,7,8,0,4,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step89258 : Forces 13 101 10 [1,0,0,7,8,0,4,6,0,9,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883106962882),(1667,p 0x631838a1082)] ?_
  decide +kernel

theorem step42969 : Forces 13 101 9 [1,0,0,7,8,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89254⟩, step89255⟩, True.intro⟩, True.intro⟩, step89256⟩, True.intro⟩, True.intro⟩, step89257⟩, step89258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89259 : Forces 13 101 10 [1,0,0,7,0,8,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step89260 : Forces 13 101 10 [1,9,0,7,0,8,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step231993 : Forces 13 101 12 [1,0,9,7,0,8,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step231994 : Forces 13 101 12 [1,11,9,7,0,8,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step231995 : Forces 13 101 12 [1,0,9,7,11,8,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step231996 : Forces 13 101 12 [1,0,9,7,0,8,4,6,11,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520628e2d462641481ca3162882),(2143,p 0xa1082)] ?_
  decide +kernel

theorem step231997 : Forces 13 101 12 [1,0,9,7,0,8,4,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151817 : Forces 13 101 11 [1,0,9,7,0,8,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231994⟩, True.intro⟩, True.intro⟩, step231995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231996⟩, step231997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89261 : Forces 13 101 10 [1,0,9,7,0,8,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151817
  decide +kernel

theorem step89262 : Forces 13 101 10 [1,0,0,7,9,8,4,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89263 : Forces 13 101 10 [1,0,0,7,0,8,4,6,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89264 : Forces 13 101 10 [1,0,0,7,0,8,4,6,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42970 : Forces 13 101 9 [1,0,0,7,0,8,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89260⟩, step89261⟩, True.intro⟩, step89262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89263⟩, step89264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42971 : Forces 13 101 9 [1,0,0,7,0,0,4,6,8,0,3,2] [] Required := by
  refine priced 10000 [(638,p 0x326292314818a3934c82906962882),(213,p 0x326292314816a3934472905922082),(213,p 0x731838a1082),(1596,p 0x38a1082)] ?_
  decide +kernel

theorem step42972 : Forces 13 101 9 [1,0,0,7,0,0,4,6,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0x1931281693913c72905922082),(4,p 0x12948f2c529048a1082),(1,p 0x4a5234529438a1082)] ?_
  decide +kernel

theorem step19280 : Forces 13 101 8 [1,0,0,7,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42967⟩, step42968⟩, True.intro⟩, step42969⟩, step42970⟩, True.intro⟩, True.intro⟩, step42971⟩, step42972⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
