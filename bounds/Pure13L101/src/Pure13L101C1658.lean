import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42880 : Forces 13 101 9 [1,0,7,0,6,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step151653 : Forces 13 101 11 [1,8,7,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step151654 : Forces 13 101 11 [1,8,7,10,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step151655 : Forces 13 101 11 [1,8,7,0,6,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step231692 : Forces 13 101 12 [1,8,7,0,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step326150 : Forces 13 101 13 [1,8,7,11,6,0,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step326151 : Forces 13 101 13 [1,8,7,11,6,12,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step326152 : Forces 13 101 13 [1,8,7,11,6,0,4,10,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step326153 : Forces 13 101 13 [1,8,7,11,6,0,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231693 : Forces 13 101 12 [1,8,7,11,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step326150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326151⟩, True.intro⟩, True.intro⟩, step326152⟩, step326153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231694 : Forces 13 101 12 [1,8,7,0,6,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step326154 : Forces 13 101 13 [1,8,7,0,6,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step326155 : Forces 13 101 13 [1,8,7,12,6,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step326156 : Forces 13 101 13 [1,8,7,0,6,12,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step326157 : Forces 13 101 13 [1,8,7,0,6,0,4,10,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231695 : Forces 13 101 12 [1,8,7,0,6,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step326154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326155⟩, True.intro⟩, step326156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231696 : Forces 13 101 12 [1,8,7,0,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151656 : Forces 13 101 11 [1,8,7,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231693⟩, True.intro⟩, step231694⟩, True.intro⟩, True.intro⟩, step231695⟩, step231696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231697 : Forces 13 101 12 [1,8,7,0,6,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step231698 : Forces 13 101 12 [1,8,7,11,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step231699 : Forces 13 101 12 [1,8,7,0,6,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231700 : Forces 13 101 12 [1,8,7,0,6,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231701 : Forces 13 101 12 [1,8,7,0,6,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151657 : Forces 13 101 11 [1,8,7,0,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231698⟩, True.intro⟩, step231699⟩, True.intro⟩, step231700⟩, True.intro⟩, step231701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151658 : Forces 13 101 11 [1,8,7,0,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89035 : Forces 13 101 10 [1,8,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151654⟩, True.intro⟩, step151655⟩, True.intro⟩, step151656⟩, step151657⟩, step151658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42881 : Forces 13 101 9 [1,8,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89035
  decide +kernel

theorem step89036 : Forces 13 101 10 [1,0,7,8,6,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step89037 : Forces 13 101 10 [1,9,7,8,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step89038 : Forces 13 101 10 [1,0,7,8,6,9,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step151659 : Forces 13 101 11 [1,0,7,8,6,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151660 : Forces 13 101 11 [1,10,7,8,6,0,4,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step151661 : Forces 13 101 11 [1,0,7,8,6,10,4,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step151662 : Forces 13 101 11 [1,0,7,8,6,0,4,9,10,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151663 : Forces 13 101 11 [1,0,7,8,6,0,4,9,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89039 : Forces 13 101 10 [1,0,7,8,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151661⟩, True.intro⟩, True.intro⟩, step151662⟩, step151663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89040 : Forces 13 101 10 [1,0,7,8,6,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(461,p 0x19314932620e4c831439881cc3162882),(131,p 0xc98a495250722398a1cc4162882),(461,p 0xc98a493250722398a1cc4162882),(131,p 0xc98a493250722398a18c4162882),(263,p 0x21080a1082)] ?_
  decide +kernel

theorem step89041 : Forces 13 101 10 [1,0,7,8,6,0,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step42882 : Forces 13 101 9 [1,0,7,8,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89038⟩, True.intro⟩, step89039⟩, step89040⟩, step89041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89042 : Forces 13 101 10 [1,0,7,0,6,8,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step231702 : Forces 13 101 12 [1,9,7,0,6,8,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step231703 : Forces 13 101 12 [1,9,7,11,6,8,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step231704 : Forces 13 101 12 [1,9,7,0,6,8,4,11,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step392363 : Forces 13 101 14 [1,9,7,0,6,8,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392364 : Forces 13 101 14 [1,9,7,13,6,8,4,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step392365 : Forces 13 101 14 [1,9,7,0,6,8,4,13,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step392366 : Forces 13 101 14 [1,9,7,0,6,8,4,0,11,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step326158 : Forces 13 101 13 [1,9,7,0,6,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392365⟩, True.intro⟩, step392366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231705 : Forces 13 101 12 [1,9,7,0,6,8,4,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326158
  decide +kernel

theorem step231706 : Forces 13 101 12 [1,9,7,0,6,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151664 : Forces 13 101 11 [1,9,7,0,6,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231704⟩, step231705⟩, step231706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89043 : Forces 13 101 10 [1,9,7,0,6,8,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151664
  decide +kernel

theorem step89044 : Forces 13 101 10 [1,0,7,9,6,8,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step89045 : Forces 13 101 10 [1,0,7,0,6,8,4,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step151665 : Forces 13 101 11 [1,0,7,0,6,8,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151666 : Forces 13 101 11 [1,10,7,0,6,8,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step151667 : Forces 13 101 11 [1,0,7,10,6,8,4,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151668 : Forces 13 101 11 [1,0,7,0,6,8,4,10,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step151669 : Forces 13 101 11 [1,0,7,0,6,8,4,0,9,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0xb92838d14830e1882),(278,p 0x990838d14830e1882),(833,p 0x990838b14830e1882),(556,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step89046 : Forces 13 101 10 [1,0,7,0,6,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151666⟩, True.intro⟩, step151667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151668⟩, True.intro⟩, step151669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89047 : Forces 13 101 10 [1,0,7,0,6,8,4,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step42883 : Forces 13 101 9 [1,0,7,0,6,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89043⟩, True.intro⟩, step89044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89045⟩, step89046⟩, step89047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89048 : Forces 13 101 10 [1,0,7,0,6,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step231707 : Forces 13 101 12 [1,9,7,0,6,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step231708 : Forces 13 101 12 [1,9,7,11,6,0,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step231709 : Forces 13 101 12 [1,9,7,0,6,11,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step392367 : Forces 13 101 14 [1,9,7,0,6,0,4,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392368 : Forces 13 101 14 [1,9,7,13,6,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step392369 : Forces 13 101 14 [1,9,7,0,6,13,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step392370 : Forces 13 101 14 [1,9,7,0,6,0,4,8,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326159 : Forces 13 101 13 [1,9,7,0,6,0,4,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step392367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392368⟩, True.intro⟩, step392369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231710 : Forces 13 101 12 [1,9,7,0,6,0,4,8,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step326159
  decide +kernel

theorem step231711 : Forces 13 101 12 [1,9,7,0,6,0,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151670 : Forces 13 101 11 [1,9,7,0,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231708⟩, True.intro⟩, step231709⟩, True.intro⟩, True.intro⟩, step231710⟩, step231711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89049 : Forces 13 101 10 [1,9,7,0,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151670
  decide +kernel

theorem step151671 : Forces 13 101 11 [1,0,7,9,6,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step392371 : Forces 13 101 14 [1,10,7,9,6,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392372 : Forces 13 101 14 [1,10,7,9,6,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step427215 : Forces 13 101 15 [1,10,7,9,6,0,4,8,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427216 : Forces 13 101 15 [1,10,7,9,6,14,4,8,13,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step427217 : Forces 13 101 15 [1,10,7,9,6,0,4,8,13,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step392373 : Forces 13 101 14 [1,10,7,9,6,0,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step427215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392374 : Forces 13 101 14 [1,10,7,9,6,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step326160 : Forces 13 101 13 [1,10,7,9,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step392371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392372⟩, True.intro⟩, True.intro⟩, step392373⟩, step392374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231712 : Forces 13 101 12 [1,10,7,9,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step326160
  decide +kernel

theorem step151672 : Forces 13 101 11 [1,10,7,9,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231712
  decide +kernel

theorem step151673 : Forces 13 101 11 [1,0,7,9,6,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step151674 : Forces 13 101 11 [1,0,7,9,6,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151675 : Forces 13 101 11 [1,0,7,9,6,0,4,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89050 : Forces 13 101 10 [1,0,7,9,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151673⟩, True.intro⟩, True.intro⟩, step151674⟩, step151675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89051 : Forces 13 101 10 [1,0,7,0,6,9,4,8,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step151676 : Forces 13 101 11 [1,0,7,0,6,0,4,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step151677 : Forces 13 101 11 [1,10,7,0,6,0,4,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step151678 : Forces 13 101 11 [1,0,7,10,6,0,4,8,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step151679 : Forces 13 101 11 [1,0,7,0,6,10,4,8,9,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151680 : Forces 13 101 11 [1,0,7,0,6,0,4,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step89052 : Forces 13 101 10 [1,0,7,0,6,0,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step151676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151677⟩, True.intro⟩, step151678⟩, True.intro⟩, step151679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89053 : Forces 13 101 10 [1,0,7,0,6,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42884 : Forces 13 101 9 [1,0,7,0,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step89048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89049⟩, True.intro⟩, step89050⟩, True.intro⟩, step89051⟩, True.intro⟩, True.intro⟩, step89052⟩, step89053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89054 : Forces 13 101 10 [1,0,7,0,6,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step231713 : Forces 13 101 12 [1,9,7,0,6,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step231714 : Forces 13 101 12 [1,9,7,11,6,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step231715 : Forces 13 101 12 [1,9,7,0,6,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step326161 : Forces 13 101 13 [1,9,7,0,6,0,4,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step326162 : Forces 13 101 13 [1,9,7,12,6,0,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step326163 : Forces 13 101 13 [1,9,7,0,6,12,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step326164 : Forces 13 101 13 [1,9,7,0,6,0,4,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231716 : Forces 13 101 12 [1,9,7,0,6,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step326161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326162⟩, True.intro⟩, step326163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231717 : Forces 13 101 12 [1,9,7,0,6,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151681 : Forces 13 101 11 [1,9,7,0,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231714⟩, True.intro⟩, step231715⟩, True.intro⟩, step231716⟩, True.intro⟩, step231717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89055 : Forces 13 101 10 [1,9,7,0,6,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151681
  decide +kernel

theorem step151682 : Forces 13 101 11 [1,0,7,9,6,0,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step151683 : Forces 13 101 11 [1,10,7,9,6,0,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step151684 : Forces 13 101 11 [1,0,7,9,6,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step151685 : Forces 13 101 11 [1,0,7,9,6,0,4,10,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151686 : Forces 13 101 11 [1,0,7,9,6,0,4,0,8,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89056 : Forces 13 101 10 [1,0,7,9,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151684⟩, True.intro⟩, step151685⟩, True.intro⟩, step151686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151687 : Forces 13 101 11 [1,0,7,0,6,9,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step326165 : Forces 13 101 13 [1,10,7,0,6,9,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326166 : Forces 13 101 13 [1,10,7,12,6,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step427218 : Forces 13 101 15 [1,10,7,0,6,9,4,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427219 : Forces 13 101 15 [1,10,7,14,6,9,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step427220 : Forces 13 101 15 [1,10,7,0,6,9,4,12,8,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step392375 : Forces 13 101 14 [1,10,7,0,6,9,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step427218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326167 : Forces 13 101 13 [1,10,7,0,6,9,4,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392375
  decide +kernel

theorem step326168 : Forces 13 101 13 [1,10,7,0,6,9,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231718 : Forces 13 101 12 [1,10,7,0,6,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step326165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326167⟩, True.intro⟩, step326168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151688 : Forces 13 101 11 [1,10,7,0,6,9,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231718
  decide +kernel

theorem step151689 : Forces 13 101 11 [1,0,7,10,6,9,4,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151690 : Forces 13 101 11 [1,0,7,0,6,9,4,10,8,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151691 : Forces 13 101 11 [1,0,7,0,6,9,4,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89057 : Forces 13 101 10 [1,0,7,0,6,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151688⟩, True.intro⟩, step151689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151690⟩, True.intro⟩, step151691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151692 : Forces 13 101 11 [1,0,7,0,6,0,4,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step151693 : Forces 13 101 11 [1,10,7,0,6,0,4,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step151694 : Forces 13 101 11 [1,0,7,10,6,0,4,9,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step151695 : Forces 13 101 11 [1,0,7,0,6,10,4,9,8,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151696 : Forces 13 101 11 [1,0,7,0,6,0,4,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89058 : Forces 13 101 10 [1,0,7,0,6,0,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step151692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151693⟩, True.intro⟩, step151694⟩, True.intro⟩, step151695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89059 : Forces 13 101 10 [1,0,7,0,6,0,4,0,8,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step42885 : Forces 13 101 9 [1,0,7,0,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step89054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89055⟩, True.intro⟩, step89056⟩, True.intro⟩, step89057⟩, True.intro⟩, step89058⟩, True.intro⟩, step89059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89060 : Forces 13 101 10 [1,0,7,0,6,0,4,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step89061 : Forces 13 101 10 [1,9,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x32990838f1cc5162906),(714,p 0x26890838f18c5162106),(2143,p 0x2689083863182108)] ?_
  decide +kernel

theorem step89062 : Forces 13 101 10 [1,0,7,9,6,0,4,0,0,8,3,2] [] Required := by
  refine priced 10000 [(625,p 0xcb2620e44831439881cc3162882),(208,p 0x32990838f1cc5122082),(521,p 0x2a890838f1cc50e1882),(417,p 0x9a2420e1cc60e1882)] ?_
  decide +kernel

theorem step89063 : Forces 13 101 10 [1,0,7,0,6,9,4,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step89064 : Forces 13 101 10 [1,0,7,0,6,0,4,9,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89065 : Forces 13 101 10 [1,0,7,0,6,0,4,0,9,8,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42886 : Forces 13 101 9 [1,0,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step89060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89061⟩, True.intro⟩, step89062⟩, True.intro⟩, step89063⟩, True.intro⟩, step89064⟩, step89065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19263 : Forces 13 101 8 [1,0,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42881⟩, True.intro⟩, step42882⟩, True.intro⟩, step42883⟩, True.intro⟩, step42884⟩, step42885⟩, step42886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42887 : Forces 13 101 9 [1,0,0,7,6,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step151697 : Forces 13 101 11 [1,8,0,7,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step151698 : Forces 13 101 11 [1,8,10,7,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step231719 : Forces 13 101 12 [1,8,0,7,6,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231720 : Forces 13 101 12 [1,8,11,7,6,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step326169 : Forces 13 101 13 [1,8,0,7,6,10,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step326170 : Forces 13 101 13 [1,8,12,7,6,10,4,11,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step326171 : Forces 13 101 13 [1,8,0,7,6,10,4,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step326172 : Forces 13 101 13 [1,8,0,7,6,10,4,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231721 : Forces 13 101 12 [1,8,0,7,6,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step326169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326171⟩, step326172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326173 : Forces 13 101 13 [1,8,0,7,6,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326174 : Forces 13 101 13 [1,8,12,7,6,10,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step326175 : Forces 13 101 13 [1,8,0,7,6,10,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step326176 : Forces 13 101 13 [1,8,0,7,6,10,4,0,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step231722 : Forces 13 101 12 [1,8,0,7,6,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326175⟩, True.intro⟩, step326176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231723 : Forces 13 101 12 [1,8,0,7,6,10,4,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step151699 : Forces 13 101 11 [1,8,0,7,6,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231721⟩, step231722⟩, step231723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231724 : Forces 13 101 12 [1,8,0,7,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step326177 : Forces 13 101 13 [1,8,11,7,6,0,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step326178 : Forces 13 101 13 [1,8,11,7,6,12,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step326179 : Forces 13 101 13 [1,8,11,7,6,0,4,10,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step326180 : Forces 13 101 13 [1,8,11,7,6,0,4,10,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step231725 : Forces 13 101 12 [1,8,11,7,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step326177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326178⟩, True.intro⟩, True.intro⟩, step326179⟩, step326180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326181 : Forces 13 101 13 [1,8,0,7,6,11,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step326182 : Forces 13 101 13 [1,8,12,7,6,11,4,10,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step326183 : Forces 13 101 13 [1,8,0,7,6,11,4,10,12,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step326184 : Forces 13 101 13 [1,8,0,7,6,11,4,10,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231726 : Forces 13 101 12 [1,8,0,7,6,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step326181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326183⟩, step326184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326185 : Forces 13 101 13 [1,8,0,7,6,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326186 : Forces 13 101 13 [1,8,12,7,6,0,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step326187 : Forces 13 101 13 [1,8,0,7,6,12,4,10,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step326188 : Forces 13 101 13 [1,8,0,7,6,0,4,10,11,12,3,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step231727 : Forces 13 101 12 [1,8,0,7,6,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step326185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326186⟩, True.intro⟩, True.intro⟩, step326187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231728 : Forces 13 101 12 [1,8,0,7,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151700 : Forces 13 101 11 [1,8,0,7,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231725⟩, True.intro⟩, True.intro⟩, step231726⟩, True.intro⟩, True.intro⟩, step231727⟩, step231728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231729 : Forces 13 101 12 [1,8,0,7,6,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step231730 : Forces 13 101 12 [1,8,11,7,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step326189 : Forces 13 101 13 [1,8,0,7,6,11,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326190 : Forces 13 101 13 [1,8,12,7,6,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step326191 : Forces 13 101 13 [1,8,0,7,6,11,4,12,10,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step326192 : Forces 13 101 13 [1,8,0,7,6,11,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231731 : Forces 13 101 12 [1,8,0,7,6,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step326189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326191⟩, True.intro⟩, step326192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326193 : Forces 13 101 13 [1,8,0,7,6,0,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326194 : Forces 13 101 13 [1,8,12,7,6,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step326195 : Forces 13 101 13 [1,8,0,7,6,12,4,11,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step326196 : Forces 13 101 13 [1,8,0,7,6,0,4,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231732 : Forces 13 101 12 [1,8,0,7,6,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step326193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326194⟩, True.intro⟩, True.intro⟩, step326195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326197 : Forces 13 101 13 [1,8,0,7,6,0,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326198 : Forces 13 101 13 [1,8,12,7,6,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step326199 : Forces 13 101 13 [1,8,0,7,6,12,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326200 : Forces 13 101 13 [1,8,0,7,6,0,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231733 : Forces 13 101 12 [1,8,0,7,6,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step326197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326198⟩, True.intro⟩, True.intro⟩, step326199⟩, True.intro⟩, step326200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151701 : Forces 13 101 11 [1,8,0,7,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231730⟩, True.intro⟩, True.intro⟩, step231731⟩, True.intro⟩, step231732⟩, True.intro⟩, step231733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151702 : Forces 13 101 11 [1,8,0,7,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step89066 : Forces 13 101 10 [1,8,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151698⟩, True.intro⟩, True.intro⟩, step151699⟩, True.intro⟩, step151700⟩, step151701⟩, step151702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42888 : Forces 13 101 9 [1,8,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89066
  decide +kernel

theorem step42889 : Forces 13 101 9 [1,0,8,7,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 80 [(3,p 0x32cb2620e44831441881cc3162882),(2,p 0x19655250722398a1cc4162882),(3,p 0x19653250722398a1cc4162882),(2,p 0x19653250722398a18c4162882)] ?_
  decide +kernel

theorem step42890 : Forces 13 101 9 [1,0,0,7,6,8,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step89067 : Forces 13 101 10 [1,0,0,7,6,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step231734 : Forces 13 101 12 [1,9,0,7,6,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step427221 : Forces 13 101 15 [1,9,11,7,6,0,4,8,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step427222 : Forces 13 101 15 [1,9,11,7,6,14,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step442612 : Forces 13 101 16 [1,9,11,7,6,0,4,8,14,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442613 : Forces 13 101 16 [1,9,11,7,6,15,4,8,14,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step442614 : Forces 13 101 16 [1,9,11,7,6,0,4,8,14,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step427223 : Forces 13 101 15 [1,9,11,7,6,0,4,8,14,0,3,2] [] Required := by
  refine splitGap ?_ step442612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442615 : Forces 13 101 16 [1,9,11,7,6,0,4,8,0,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442616 : Forces 13 101 16 [1,9,11,7,6,15,4,8,0,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step442617 : Forces 13 101 16 [1,9,11,7,6,0,4,8,15,14,3,2] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step427224 : Forces 13 101 15 [1,9,11,7,6,0,4,8,0,14,3,2] [] Required := by
  refine splitGap ?_ step442615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442616⟩, True.intro⟩, True.intro⟩, step442617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392376 : Forces 13 101 14 [1,9,11,7,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step427221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427222⟩, True.intro⟩, True.intro⟩, step427223⟩, step427224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326201 : Forces 13 101 13 [1,9,11,7,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step392376
  decide +kernel

theorem step231735 : Forces 13 101 12 [1,9,11,7,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step326201
  decide +kernel

theorem step231736 : Forces 13 101 12 [1,9,0,7,6,11,4,8,0,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x65931281893894984a4a3c518828c2),(527,p 0x195494a04a4e2c418820c2),(526,p 0x6494a418c6)] ?_
  decide +kernel

theorem step231737 : Forces 13 101 12 [1,9,0,7,6,0,4,8,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step231738 : Forces 13 101 12 [1,9,0,7,6,0,4,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step151703 : Forces 13 101 11 [1,9,0,7,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231735⟩, True.intro⟩, True.intro⟩, step231736⟩, True.intro⟩, True.intro⟩, step231737⟩, step231738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89068 : Forces 13 101 10 [1,9,0,7,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151703
  decide +kernel

theorem step151704 : Forces 13 101 11 [1,0,9,7,6,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step427225 : Forces 13 101 15 [1,10,9,7,6,0,4,8,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step427226 : Forces 13 101 15 [1,10,9,7,6,14,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step427227 : Forces 13 101 15 [1,10,9,7,6,0,4,8,14,0,3,2] [] Required := by
  refine collision 2 5 7 9 22 ?_
  decide +kernel

theorem step427228 : Forces 13 101 15 [1,10,9,7,6,0,4,8,0,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392377 : Forces 13 101 14 [1,10,9,7,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step427225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427226⟩, True.intro⟩, True.intro⟩, step427227⟩, step427228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326202 : Forces 13 101 13 [1,10,9,7,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step392377
  decide +kernel

theorem step231739 : Forces 13 101 12 [1,10,9,7,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step326202
  decide +kernel

theorem step151705 : Forces 13 101 11 [1,10,9,7,6,0,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231739
  decide +kernel

theorem step151706 : Forces 13 101 11 [1,0,9,7,6,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step151707 : Forces 13 101 11 [1,0,9,7,6,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151708 : Forces 13 101 11 [1,0,9,7,6,0,4,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step89069 : Forces 13 101 10 [1,0,9,7,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151706⟩, True.intro⟩, True.intro⟩, step151707⟩, step151708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89070 : Forces 13 101 10 [1,0,0,7,6,9,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step89071 : Forces 13 101 10 [1,0,0,7,6,0,4,8,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89072 : Forces 13 101 10 [1,0,0,7,6,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42891 : Forces 13 101 9 [1,0,0,7,6,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step89067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89068⟩, step89069⟩, True.intro⟩, True.intro⟩, step89070⟩, True.intro⟩, True.intro⟩, step89071⟩, step89072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89073 : Forces 13 101 10 [1,0,0,7,6,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step231740 : Forces 13 101 12 [1,9,0,7,6,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326203 : Forces 13 101 13 [1,9,11,7,6,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326204 : Forces 13 101 13 [1,9,11,7,6,12,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step326205 : Forces 13 101 13 [1,9,11,7,6,0,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step326206 : Forces 13 101 13 [1,9,11,7,6,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step231741 : Forces 13 101 12 [1,9,11,7,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step326203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326204⟩, True.intro⟩, step326205⟩, True.intro⟩, step326206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326207 : Forces 13 101 13 [1,9,0,7,6,11,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326208 : Forces 13 101 13 [1,9,12,7,6,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step326209 : Forces 13 101 13 [1,9,0,7,6,11,4,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step326210 : Forces 13 101 13 [1,9,0,7,6,11,4,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231742 : Forces 13 101 12 [1,9,0,7,6,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step326207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326209⟩, True.intro⟩, step326210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326211 : Forces 13 101 13 [1,9,0,7,6,0,4,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326212 : Forces 13 101 13 [1,9,12,7,6,0,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step326213 : Forces 13 101 13 [1,9,0,7,6,12,4,11,8,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step326214 : Forces 13 101 13 [1,9,0,7,6,0,4,11,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231743 : Forces 13 101 12 [1,9,0,7,6,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step326211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326212⟩, True.intro⟩, True.intro⟩, step326213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326215 : Forces 13 101 13 [1,9,0,7,6,0,4,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326216 : Forces 13 101 13 [1,9,12,7,6,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step326217 : Forces 13 101 13 [1,9,0,7,6,12,4,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326218 : Forces 13 101 13 [1,9,0,7,6,0,4,12,8,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231744 : Forces 13 101 12 [1,9,0,7,6,0,4,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step326215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326216⟩, True.intro⟩, True.intro⟩, step326217⟩, True.intro⟩, step326218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151709 : Forces 13 101 11 [1,9,0,7,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231741⟩, True.intro⟩, True.intro⟩, step231742⟩, True.intro⟩, step231743⟩, True.intro⟩, step231744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89074 : Forces 13 101 10 [1,9,0,7,6,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151709
  decide +kernel

theorem step89075 : Forces 13 101 10 [1,0,9,7,6,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(461,p 0x19314932620e4c831439881cc3162882),(131,p 0xc98a495250722398a1cc4162882),(461,p 0xc98a493250722398a1cc4162882),(131,p 0xc98a493250722398a18c4162882),(263,p 0x21080a1082)] ?_
  decide +kernel

theorem step89076 : Forces 13 101 10 [1,0,0,7,6,9,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step89077 : Forces 13 101 10 [1,0,0,7,6,0,4,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step89078 : Forces 13 101 10 [1,0,0,7,6,0,4,0,8,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x64c41c99062873106962882),(3,p 0x4c941c78e628631058e1882)] ?_
  decide +kernel

theorem step42892 : Forces 13 101 9 [1,0,0,7,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step89073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89074⟩, step89075⟩, True.intro⟩, True.intro⟩, step89076⟩, True.intro⟩, step89077⟩, True.intro⟩, step89078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42893 : Forces 13 101 9 [1,0,0,7,6,0,4,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step19264 : Forces 13 101 8 [1,0,0,7,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42888⟩, step42889⟩, True.intro⟩, True.intro⟩, step42890⟩, True.intro⟩, step42891⟩, step42892⟩, step42893⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
