import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32476 : Forces 13 101 9 [1,3,6,0,7,0,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step32477 : Forces 13 101 9 [1,3,6,8,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step32478 : Forces 13 101 9 [1,3,6,0,7,8,5,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x659659290714830941478e41872083902),(3,p 0x32aa64210)] ?_
  decide +kernel

theorem step32479 : Forces 13 101 9 [1,3,6,0,7,0,5,8,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65964a4a0524e4c831468a41852082902),(1,p 0x65954a4a04a4e44831458a41842082102),(1,p 0x32a9294863182108),(1,p 0x195494a4318c),(1,p 0x325294)] ?_
  decide +kernel

theorem step200745 : Forces 13 101 12 [1,3,6,0,7,0,5,0,8,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step200746 : Forces 13 101 12 [1,3,6,11,7,0,5,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step290922 : Forces 13 101 13 [1,3,6,0,7,11,5,0,8,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step290923 : Forces 13 101 13 [1,3,6,12,7,11,5,0,8,0,0,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step290924 : Forces 13 101 13 [1,3,6,0,7,11,5,12,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c68a41852082902),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step370028 : Forces 13 101 14 [1,3,6,0,7,11,5,0,8,12,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step370029 : Forces 13 101 14 [1,3,6,13,7,11,5,0,8,12,0,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step370030 : Forces 13 101 14 [1,3,6,0,7,11,5,13,8,12,0,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step414590 : Forces 13 101 15 [1,3,6,0,7,11,5,0,8,12,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step414591 : Forces 13 101 15 [1,3,6,14,7,11,5,0,8,12,13,2] [] Required := by
  refine collision 2 5 9 12 27 ?_
  decide +kernel

theorem step414592 : Forces 13 101 15 [1,3,6,0,7,11,5,14,8,12,13,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step370031 : Forces 13 101 14 [1,3,6,0,7,11,5,0,8,12,13,2] [] Required := by
  refine splitGap ?_ step414590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290925 : Forces 13 101 13 [1,3,6,0,7,11,5,0,8,12,0,2] [] Required := by
  refine splitGap ?_ step370028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370030⟩, True.intro⟩, True.intro⟩, step370031⟩, True.intro⟩
  decide +kernel

theorem step370032 : Forces 13 101 14 [1,3,6,0,7,11,5,0,8,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step370033 : Forces 13 101 14 [1,3,6,13,7,11,5,0,8,0,12,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step370034 : Forces 13 101 14 [1,3,6,0,7,11,5,13,8,0,12,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step436575 : Forces 13 101 16 [1,3,6,0,7,11,5,0,8,13,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436576 : Forces 13 101 16 [1,3,6,15,7,11,5,0,8,13,12,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step436577 : Forces 13 101 16 [1,3,6,0,7,11,5,15,8,13,12,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step414593 : Forces 13 101 15 [1,3,6,0,7,11,5,0,8,13,12,2] [] Required := by
  refine splitGap ?_ step436575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370035 : Forces 13 101 14 [1,3,6,0,7,11,5,0,8,13,12,2] [] Required := by
  refine advance 10 12 ?_ step414593
  decide +kernel

theorem step290926 : Forces 13 101 13 [1,3,6,0,7,11,5,0,8,0,12,2] [] Required := by
  refine splitGap ?_ step370032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370034⟩, True.intro⟩, step370035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200747 : Forces 13 101 12 [1,3,6,0,7,11,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step290922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290924⟩, True.intro⟩, step290925⟩, step290926⟩, True.intro⟩
  decide +kernel

theorem step200748 : Forces 13 101 12 [1,3,6,0,7,0,5,11,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step290927 : Forces 13 101 13 [1,3,6,0,7,0,5,0,8,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step290928 : Forces 13 101 13 [1,3,6,12,7,0,5,0,8,11,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step290929 : Forces 13 101 13 [1,3,6,0,7,12,5,0,8,11,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step290930 : Forces 13 101 13 [1,3,6,0,7,0,5,12,8,11,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d24c831468a41852082902),(1,p 0xc5ac318c)] ?_
  decide +kernel

theorem step370036 : Forces 13 101 14 [1,3,6,0,7,0,5,0,8,11,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step370037 : Forces 13 101 14 [1,3,6,13,7,0,5,0,8,11,12,2] [] Required := by
  refine collision 0 4 9 11 23 ?_
  decide +kernel

theorem step370038 : Forces 13 101 14 [1,3,6,0,7,13,5,0,8,11,12,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step370039 : Forces 13 101 14 [1,3,6,0,7,0,5,13,8,11,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step290931 : Forces 13 101 13 [1,3,6,0,7,0,5,0,8,11,12,2] [] Required := by
  refine splitGap ?_ step370036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370037⟩, True.intro⟩, step370038⟩, True.intro⟩, step370039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200749 : Forces 13 101 12 [1,3,6,0,7,0,5,0,8,11,0,2] [] Required := by
  refine splitGap ?_ step290927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290928⟩, True.intro⟩, step290929⟩, True.intro⟩, step290930⟩, True.intro⟩, True.intro⟩, step290931⟩, True.intro⟩
  decide +kernel

theorem step290932 : Forces 13 101 13 [1,3,6,0,7,0,5,0,8,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step290933 : Forces 13 101 13 [1,3,6,12,7,0,5,0,8,0,11,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step414594 : Forces 13 101 15 [1,3,6,0,7,12,5,0,8,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step414595 : Forces 13 101 15 [1,3,6,14,7,12,5,0,8,0,11,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step414596 : Forces 13 101 15 [1,3,6,0,7,12,5,14,8,0,11,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step436578 : Forces 13 101 16 [1,3,6,0,7,12,5,0,8,14,11,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436579 : Forces 13 101 16 [1,3,6,15,7,12,5,0,8,14,11,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step445992 : Forces 13 101 17 [1,3,6,0,7,12,5,15,8,14,11,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step445993 : Forces 13 101 17 [1,3,6,16,7,12,5,15,8,14,11,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step436580 : Forces 13 101 16 [1,3,6,0,7,12,5,15,8,14,11,2] [] Required := by
  refine splitGap ?_ step445992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414597 : Forces 13 101 15 [1,3,6,0,7,12,5,0,8,14,11,2] [] Required := by
  refine splitGap ?_ step436578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370040 : Forces 13 101 14 [1,3,6,0,7,12,5,0,8,0,11,2] [] Required := by
  refine splitGap ?_ step414594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414596⟩, True.intro⟩, step414597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290934 : Forces 13 101 13 [1,3,6,0,7,12,5,0,8,0,11,2] [] Required := by
  refine advance 10 12 ?_ step370040
  decide +kernel

theorem step414598 : Forces 13 101 15 [1,3,6,0,7,0,5,12,8,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414599 : Forces 13 101 15 [1,3,6,14,7,0,5,12,8,0,11,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step436581 : Forces 13 101 16 [1,3,6,0,7,14,5,12,8,0,11,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436582 : Forces 13 101 16 [1,3,6,15,7,14,5,12,8,0,11,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step436583 : Forces 13 101 16 [1,3,6,0,7,14,5,12,8,15,11,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step414600 : Forces 13 101 15 [1,3,6,0,7,14,5,12,8,0,11,2] [] Required := by
  refine splitGap ?_ step436581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414601 : Forces 13 101 15 [1,3,6,0,7,0,5,12,8,14,11,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step370041 : Forces 13 101 14 [1,3,6,0,7,0,5,12,8,0,11,2] [] Required := by
  refine splitGap ?_ step414598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414599⟩, True.intro⟩, step414600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290935 : Forces 13 101 13 [1,3,6,0,7,0,5,12,8,0,11,2] [] Required := by
  refine advance 10 12 ?_ step370041
  decide +kernel

theorem step290936 : Forces 13 101 13 [1,3,6,0,7,0,5,0,8,12,11,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step200750 : Forces 13 101 12 [1,3,6,0,7,0,5,0,8,0,11,2] [] Required := by
  refine splitGap ?_ step290932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290933⟩, True.intro⟩, step290934⟩, True.intro⟩, step290935⟩, True.intro⟩, step290936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126494 : Forces 13 101 11 [1,3,6,0,7,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step200745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200746⟩, True.intro⟩, step200747⟩, True.intro⟩, step200748⟩, True.intro⟩, step200749⟩, step200750⟩, True.intro⟩
  decide +kernel

theorem step69408 : Forces 13 101 10 [1,3,6,0,7,0,5,0,8,0,0,2] [] Required := by
  refine advance 0 3 ?_ step126494
  decide +kernel

theorem step32480 : Forces 13 101 9 [1,3,6,0,7,0,5,0,8,0,0,2] [] Required := by
  refine advance 1 3 ?_ step69408
  decide +kernel

theorem step200751 : Forces 13 101 12 [1,3,6,0,7,0,5,0,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step200752 : Forces 13 101 12 [1,3,6,11,7,0,5,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step290937 : Forces 13 101 13 [1,3,6,0,7,11,5,0,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step290938 : Forces 13 101 13 [1,3,6,12,7,11,5,0,0,8,0,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step370042 : Forces 13 101 14 [1,3,6,0,7,11,5,12,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step370043 : Forces 13 101 14 [1,3,6,13,7,11,5,12,0,8,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step414602 : Forces 13 101 15 [1,3,6,0,7,11,5,12,13,8,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step414603 : Forces 13 101 15 [1,3,6,14,7,11,5,12,13,8,0,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step414604 : Forces 13 101 15 [1,3,6,0,7,11,5,12,13,8,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step370044 : Forces 13 101 14 [1,3,6,0,7,11,5,12,13,8,0,2] [] Required := by
  refine splitGap ?_ step414602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414604⟩, True.intro⟩
  decide +kernel

theorem step370045 : Forces 13 101 14 [1,3,6,0,7,11,5,12,0,8,13,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step290939 : Forces 13 101 13 [1,3,6,0,7,11,5,12,0,8,0,2] [] Required := by
  refine splitGap ?_ step370042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370044⟩, True.intro⟩, step370045⟩, True.intro⟩
  decide +kernel

theorem step370046 : Forces 13 101 14 [1,3,6,0,7,11,5,0,12,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step370047 : Forces 13 101 14 [1,3,6,13,7,11,5,0,12,8,0,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step370048 : Forces 13 101 14 [1,3,6,0,7,11,5,13,12,8,0,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370049 : Forces 13 101 14 [1,3,6,0,7,11,5,0,12,8,13,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step290940 : Forces 13 101 13 [1,3,6,0,7,11,5,0,12,8,0,2] [] Required := by
  refine splitGap ?_ step370046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370048⟩, True.intro⟩, True.intro⟩, step370049⟩, True.intro⟩
  decide +kernel

theorem step290941 : Forces 13 101 13 [1,3,6,0,7,11,5,0,0,8,12,2] [] Required := by
  refine priced 10000 [(3333,p 0x5512107162106),(3334,p 0x264210)] ?_
  decide +kernel

theorem step200753 : Forces 13 101 12 [1,3,6,0,7,11,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step290937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290939⟩, step290940⟩, True.intro⟩, step290941⟩, True.intro⟩
  decide +kernel

theorem step290942 : Forces 13 101 13 [1,3,6,0,7,0,5,11,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step290943 : Forces 13 101 13 [1,3,6,12,7,0,5,11,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step370050 : Forces 13 101 14 [1,3,6,0,7,12,5,11,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step370051 : Forces 13 101 14 [1,3,6,13,7,12,5,11,0,8,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step370052 : Forces 13 101 14 [1,3,6,0,7,12,5,11,13,8,0,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step414605 : Forces 13 101 15 [1,3,6,0,7,12,5,11,0,8,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step414606 : Forces 13 101 15 [1,3,6,14,7,12,5,11,0,8,13,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step414607 : Forces 13 101 15 [1,3,6,0,7,12,5,11,14,8,13,2] [] Required := by
  refine collision 4 8 8 11 35 ?_
  decide +kernel

theorem step370053 : Forces 13 101 14 [1,3,6,0,7,12,5,11,0,8,13,2] [] Required := by
  refine splitGap ?_ step414605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290944 : Forces 13 101 13 [1,3,6,0,7,12,5,11,0,8,0,2] [] Required := by
  refine splitGap ?_ step370050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370052⟩, True.intro⟩, step370053⟩, True.intro⟩
  decide +kernel

theorem step370054 : Forces 13 101 14 [1,3,6,0,7,0,5,11,12,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step370055 : Forces 13 101 14 [1,3,6,13,7,0,5,11,12,8,0,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step370056 : Forces 13 101 14 [1,3,6,0,7,13,5,11,12,8,0,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step370057 : Forces 13 101 14 [1,3,6,0,7,0,5,11,12,8,13,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step290945 : Forces 13 101 13 [1,3,6,0,7,0,5,11,12,8,0,2] [] Required := by
  refine splitGap ?_ step370054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370055⟩, True.intro⟩, step370056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370057⟩, True.intro⟩
  decide +kernel

theorem step370058 : Forces 13 101 14 [1,3,6,0,7,0,5,11,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step370059 : Forces 13 101 14 [1,3,6,13,7,0,5,11,0,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step370060 : Forces 13 101 14 [1,3,6,0,7,13,5,11,0,8,12,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step436584 : Forces 13 101 16 [1,3,6,0,7,0,5,11,13,8,12,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436585 : Forces 13 101 16 [1,3,6,15,7,0,5,11,13,8,12,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step436586 : Forces 13 101 16 [1,3,6,0,7,15,5,11,13,8,12,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step414608 : Forces 13 101 15 [1,3,6,0,7,0,5,11,13,8,12,2] [] Required := by
  refine splitGap ?_ step436584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436585⟩, True.intro⟩, step436586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370061 : Forces 13 101 14 [1,3,6,0,7,0,5,11,13,8,12,2] [] Required := by
  refine advance 10 12 ?_ step414608
  decide +kernel

theorem step290946 : Forces 13 101 13 [1,3,6,0,7,0,5,11,0,8,12,2] [] Required := by
  refine splitGap ?_ step370058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370059⟩, True.intro⟩, step370060⟩, True.intro⟩, True.intro⟩, step370061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200754 : Forces 13 101 12 [1,3,6,0,7,0,5,11,0,8,0,2] [] Required := by
  refine splitGap ?_ step290942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290943⟩, True.intro⟩, step290944⟩, True.intro⟩, True.intro⟩, step290945⟩, True.intro⟩, step290946⟩, True.intro⟩
  decide +kernel

theorem step290947 : Forces 13 101 13 [1,3,6,0,7,0,5,0,11,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step290948 : Forces 13 101 13 [1,3,6,12,7,0,5,0,11,8,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step290949 : Forces 13 101 13 [1,3,6,0,7,12,5,0,11,8,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step370062 : Forces 13 101 14 [1,3,6,0,7,0,5,12,11,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step370063 : Forces 13 101 14 [1,3,6,13,7,0,5,12,11,8,0,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step370064 : Forces 13 101 14 [1,3,6,0,7,13,5,12,11,8,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step370065 : Forces 13 101 14 [1,3,6,0,7,0,5,12,11,8,13,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step290950 : Forces 13 101 13 [1,3,6,0,7,0,5,12,11,8,0,2] [] Required := by
  refine splitGap ?_ step370062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370063⟩, True.intro⟩, step370064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370065⟩, True.intro⟩
  decide +kernel

theorem step370066 : Forces 13 101 14 [1,3,6,0,7,0,5,0,11,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step370067 : Forces 13 101 14 [1,3,6,13,7,0,5,0,11,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step370068 : Forces 13 101 14 [1,3,6,0,7,13,5,0,11,8,12,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step370069 : Forces 13 101 14 [1,3,6,0,7,0,5,13,11,8,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step290951 : Forces 13 101 13 [1,3,6,0,7,0,5,0,11,8,12,2] [] Required := by
  refine splitGap ?_ step370066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370067⟩, True.intro⟩, step370068⟩, True.intro⟩, step370069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200755 : Forces 13 101 12 [1,3,6,0,7,0,5,0,11,8,0,2] [] Required := by
  refine splitGap ?_ step290947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290948⟩, True.intro⟩, step290949⟩, True.intro⟩, step290950⟩, True.intro⟩, True.intro⟩, step290951⟩, True.intro⟩
  decide +kernel

theorem step200756 : Forces 13 101 12 [1,3,6,0,7,0,5,0,0,8,11,2] [] Required := by
  refine priced 20 [(1,p 0xcaa4a0e44731458a41852082902),(2,p 0xaa6420e3c731458a41842082102),(7,p 0x4c8420318c)] ?_
  decide +kernel

theorem step126495 : Forces 13 101 11 [1,3,6,0,7,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step200751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200752⟩, True.intro⟩, step200753⟩, True.intro⟩, step200754⟩, step200755⟩, True.intro⟩, step200756⟩, True.intro⟩
  decide +kernel

theorem step69409 : Forces 13 101 10 [1,3,6,0,7,0,5,0,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step126495
  decide +kernel

theorem step32481 : Forces 13 101 9 [1,3,6,0,7,0,5,0,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step69409
  decide +kernel

theorem step32482 : Forces 13 101 9 [1,3,6,0,7,0,5,0,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14509 : Forces 13 101 8 [1,3,6,0,7,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32477⟩, True.intro⟩, step32478⟩, True.intro⟩, step32479⟩, step32480⟩, step32481⟩, step32482⟩, True.intro⟩
  decide +kernel

theorem step14510 : Forces 13 101 8 [1,3,6,0,0,7,5,0,0,0,0,2] [] Required := by
  refine priced 50 [(1,p 0xcb2caa520e25062278c41862083102),(4,p 0xcb2aa64a0e21061e58841842082102),(1,p 0xcb2aa6420e21061e58841842082102),(12,p 0x195532108162108),(5,p 0x154c8420294a),(5,p 0x2a4a52)] ?_
  decide +kernel

theorem step14511 : Forces 13 101 8 [1,3,6,0,0,0,5,7,0,0,0,2] [] Required := by
  refine priced 10000 [(227,p 0xcb2c94940a49c9a268a41852082902),(114,p 0xcb2a94940949c89e58a41852082902),(1136,p 0xcb2a94940949c89e58841842082102),(114,p 0x196494a479a58841842082102),(795,p 0x195494a47962108),(796,p 0x195494a4294a)] ?_
  decide +kernel

theorem step32483 : Forces 13 101 9 [1,3,6,0,0,0,5,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step32484 : Forces 13 101 9 [1,3,6,8,0,0,5,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step200757 : Forces 13 101 12 [1,3,6,0,8,0,5,0,7,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step200758 : Forces 13 101 12 [1,3,6,11,8,0,5,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step290952 : Forces 13 101 13 [1,3,6,0,8,11,5,0,7,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step290953 : Forces 13 101 13 [1,3,6,12,8,11,5,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step290954 : Forces 13 101 13 [1,3,6,0,8,11,5,12,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step290955 : Forces 13 101 13 [1,3,6,0,8,11,5,0,7,12,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step370070 : Forces 13 101 14 [1,3,6,0,8,11,5,0,7,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step370071 : Forces 13 101 14 [1,3,6,13,8,11,5,0,7,0,12,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step436587 : Forces 13 101 16 [1,3,6,0,8,11,5,13,7,0,12,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436588 : Forces 13 101 16 [1,3,6,15,8,11,5,13,7,0,12,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step436589 : Forces 13 101 16 [1,3,6,0,8,11,5,13,7,15,12,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step414609 : Forces 13 101 15 [1,3,6,0,8,11,5,13,7,0,12,2] [] Required := by
  refine splitGap ?_ step436587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370072 : Forces 13 101 14 [1,3,6,0,8,11,5,13,7,0,12,2] [] Required := by
  refine advance 10 12 ?_ step414609
  decide +kernel

theorem step436590 : Forces 13 101 16 [1,3,6,0,8,11,5,0,7,13,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436591 : Forces 13 101 16 [1,3,6,15,8,11,5,0,7,13,12,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step436592 : Forces 13 101 16 [1,3,6,0,8,11,5,15,7,13,12,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step414610 : Forces 13 101 15 [1,3,6,0,8,11,5,0,7,13,12,2] [] Required := by
  refine splitGap ?_ step436590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370073 : Forces 13 101 14 [1,3,6,0,8,11,5,0,7,13,12,2] [] Required := by
  refine advance 10 12 ?_ step414610
  decide +kernel

theorem step290956 : Forces 13 101 13 [1,3,6,0,8,11,5,0,7,0,12,2] [] Required := by
  refine splitGap ?_ step370070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370072⟩, True.intro⟩, step370073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200759 : Forces 13 101 12 [1,3,6,0,8,11,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step290952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290954⟩, True.intro⟩, step290955⟩, step290956⟩, True.intro⟩
  decide +kernel

theorem step200760 : Forces 13 101 12 [1,3,6,0,8,0,5,11,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step290957 : Forces 13 101 13 [1,3,6,0,8,0,5,0,7,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step290958 : Forces 13 101 13 [1,3,6,12,8,0,5,0,7,11,0,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step370074 : Forces 13 101 14 [1,3,6,0,8,12,5,0,7,11,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step370075 : Forces 13 101 14 [1,3,6,13,8,12,5,0,7,11,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step370076 : Forces 13 101 14 [1,3,6,0,8,12,5,13,7,11,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step414611 : Forces 13 101 15 [1,3,6,0,8,12,5,0,7,11,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step414612 : Forces 13 101 15 [1,3,6,14,8,12,5,0,7,11,13,2] [] Required := by
  refine collision 0 4 9 11 24 ?_
  decide +kernel

theorem step414613 : Forces 13 101 15 [1,3,6,0,8,12,5,14,7,11,13,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step370077 : Forces 13 101 14 [1,3,6,0,8,12,5,0,7,11,13,2] [] Required := by
  refine splitGap ?_ step414611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290959 : Forces 13 101 13 [1,3,6,0,8,12,5,0,7,11,0,2] [] Required := by
  refine splitGap ?_ step370074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370076⟩, True.intro⟩, True.intro⟩, step370077⟩, True.intro⟩
  decide +kernel

theorem step290960 : Forces 13 101 13 [1,3,6,0,8,0,5,12,7,11,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d24c831468a41852082902),(1,p 0xc5ac318c)] ?_
  decide +kernel

theorem step370078 : Forces 13 101 14 [1,3,6,0,8,0,5,0,7,11,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step370079 : Forces 13 101 14 [1,3,6,13,8,0,5,0,7,11,12,2] [] Required := by
  refine collision 0 4 9 11 23 ?_
  decide +kernel

theorem step370080 : Forces 13 101 14 [1,3,6,0,8,13,5,0,7,11,12,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step370081 : Forces 13 101 14 [1,3,6,0,8,0,5,13,7,11,12,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step290961 : Forces 13 101 13 [1,3,6,0,8,0,5,0,7,11,12,2] [] Required := by
  refine splitGap ?_ step370078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370079⟩, True.intro⟩, step370080⟩, True.intro⟩, step370081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200761 : Forces 13 101 12 [1,3,6,0,8,0,5,0,7,11,0,2] [] Required := by
  refine splitGap ?_ step290957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290958⟩, True.intro⟩, step290959⟩, True.intro⟩, step290960⟩, True.intro⟩, True.intro⟩, step290961⟩, True.intro⟩
  decide +kernel

theorem step290962 : Forces 13 101 13 [1,3,6,0,8,0,5,0,7,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step290963 : Forces 13 101 13 [1,3,6,12,8,0,5,0,7,0,11,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step414614 : Forces 13 101 15 [1,3,6,0,8,12,5,0,7,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step414615 : Forces 13 101 15 [1,3,6,14,8,12,5,0,7,0,11,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step436593 : Forces 13 101 16 [1,3,6,0,8,12,5,14,7,0,11,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436594 : Forces 13 101 16 [1,3,6,15,8,12,5,14,7,0,11,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step436595 : Forces 13 101 16 [1,3,6,0,8,12,5,14,7,15,11,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step414616 : Forces 13 101 15 [1,3,6,0,8,12,5,14,7,0,11,2] [] Required := by
  refine splitGap ?_ step436593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414617 : Forces 13 101 15 [1,3,6,0,8,12,5,0,7,14,11,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step370082 : Forces 13 101 14 [1,3,6,0,8,12,5,0,7,0,11,2] [] Required := by
  refine splitGap ?_ step414614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414616⟩, True.intro⟩, step414617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290964 : Forces 13 101 13 [1,3,6,0,8,12,5,0,7,0,11,2] [] Required := by
  refine advance 10 12 ?_ step370082
  decide +kernel

theorem step414618 : Forces 13 101 15 [1,3,6,0,8,0,5,12,7,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414619 : Forces 13 101 15 [1,3,6,14,8,0,5,12,7,0,11,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step414620 : Forces 13 101 15 [1,3,6,0,8,14,5,12,7,0,11,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step414621 : Forces 13 101 15 [1,3,6,0,8,0,5,12,7,14,11,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902)] ?_
  decide +kernel

theorem step370083 : Forces 13 101 14 [1,3,6,0,8,0,5,12,7,0,11,2] [] Required := by
  refine splitGap ?_ step414618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414619⟩, True.intro⟩, step414620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290965 : Forces 13 101 13 [1,3,6,0,8,0,5,12,7,0,11,2] [] Required := by
  refine advance 10 12 ?_ step370083
  decide +kernel

theorem step290966 : Forces 13 101 13 [1,3,6,0,8,0,5,0,7,12,11,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step200762 : Forces 13 101 12 [1,3,6,0,8,0,5,0,7,0,11,2] [] Required := by
  refine splitGap ?_ step290962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290963⟩, True.intro⟩, step290964⟩, True.intro⟩, step290965⟩, True.intro⟩, step290966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126496 : Forces 13 101 11 [1,3,6,0,8,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step200757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200758⟩, True.intro⟩, step200759⟩, True.intro⟩, step200760⟩, True.intro⟩, step200761⟩, step200762⟩, True.intro⟩
  decide +kernel

theorem step69410 : Forces 13 101 10 [1,3,6,0,8,0,5,0,7,0,0,2] [] Required := by
  refine advance 0 3 ?_ step126496
  decide +kernel

theorem step32485 : Forces 13 101 9 [1,3,6,0,8,0,5,0,7,0,0,2] [] Required := by
  refine advance 1 3 ?_ step69410
  decide +kernel

theorem step32486 : Forces 13 101 9 [1,3,6,0,0,8,5,0,7,0,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x6592949264a0e21061e58841842082102),(1666,p 0x3252942108162108),(1667,p 0xa528294a)] ?_
  decide +kernel

theorem step32487 : Forces 13 101 9 [1,3,6,0,0,0,5,8,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c99e58a41852082902),(1,p 0x64a52879a2108)] ?_
  decide +kernel

theorem step32488 : Forces 13 101 9 [1,3,6,0,0,0,5,0,7,8,0,2] [] Required := by
  refine priced 10002 [(238,p 0x64c5a862d254a41c9a268a41852082902),(714,p 0x64c5a862d254941c89e58a41842082102),(715,p 0x64c5a862d254941c79e58841842082102),(1428,p 0x1a294a),(238,p 0x318c)] ?_
  decide +kernel

theorem step32489 : Forces 13 101 9 [1,3,6,0,0,0,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14512 : Forces 13 101 8 [1,3,6,0,0,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32484⟩, step32485⟩, step32486⟩, True.intro⟩, step32487⟩, True.intro⟩, step32488⟩, step32489⟩, True.intro⟩
  decide +kernel

end Pure13L101
