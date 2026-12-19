import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42203 : Forces 13 101 9 [1,0,7,4,0,0,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step42204 : Forces 13 101 9 [1,8,7,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step42205 : Forces 13 101 9 [1,0,7,4,8,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step87293 : Forces 13 101 10 [1,0,7,4,0,8,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step87294 : Forces 13 101 10 [1,9,7,4,0,8,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step87295 : Forces 13 101 10 [1,0,7,4,9,8,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step149098 : Forces 13 101 11 [1,0,7,4,0,8,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step149099 : Forces 13 101 11 [1,10,7,4,0,8,9,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step149100 : Forces 13 101 11 [1,0,7,4,10,8,9,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step320607 : Forces 13 101 13 [1,0,7,4,0,8,9,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320608 : Forces 13 101 13 [1,12,7,4,0,8,9,6,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step320609 : Forces 13 101 13 [1,0,7,4,12,8,9,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320610 : Forces 13 101 13 [1,0,7,4,0,8,9,6,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227363 : Forces 13 101 12 [1,0,7,4,0,8,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320608⟩, True.intro⟩, True.intro⟩, step320609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149101 : Forces 13 101 11 [1,0,7,4,0,8,9,6,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227363
  decide +kernel

theorem step149102 : Forces 13 101 11 [1,0,7,4,0,8,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87296 : Forces 13 101 10 [1,0,7,4,0,8,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149099⟩, True.intro⟩, True.intro⟩, step149100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149101⟩, step149102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149103 : Forces 13 101 11 [1,0,7,4,0,8,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step149104 : Forces 13 101 11 [1,10,7,4,0,8,0,6,9,0,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step149105 : Forces 13 101 11 [1,0,7,4,10,8,0,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step320611 : Forces 13 101 13 [1,0,7,4,0,8,10,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320612 : Forces 13 101 13 [1,12,7,4,0,8,10,6,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step320613 : Forces 13 101 13 [1,0,7,4,12,8,10,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320614 : Forces 13 101 13 [1,0,7,4,0,8,10,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227364 : Forces 13 101 12 [1,0,7,4,0,8,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step320611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320612⟩, True.intro⟩, True.intro⟩, step320613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149106 : Forces 13 101 11 [1,0,7,4,0,8,10,6,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227364
  decide +kernel

theorem step149107 : Forces 13 101 11 [1,0,7,4,0,8,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87297 : Forces 13 101 10 [1,0,7,4,0,8,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149104⟩, True.intro⟩, True.intro⟩, step149105⟩, True.intro⟩, step149106⟩, True.intro⟩, True.intro⟩, step149107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149108 : Forces 13 101 11 [1,0,7,4,0,8,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step149109 : Forces 13 101 11 [1,10,7,4,0,8,0,6,0,9,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step149110 : Forces 13 101 11 [1,0,7,4,10,8,0,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step388760 : Forces 13 101 14 [1,0,7,4,0,8,10,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step388761 : Forces 13 101 14 [1,13,7,4,0,8,10,6,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step388762 : Forces 13 101 14 [1,0,7,4,13,8,10,6,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step388763 : Forces 13 101 14 [1,0,7,4,0,8,10,6,13,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step320615 : Forces 13 101 13 [1,0,7,4,0,8,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step388760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step388761⟩, True.intro⟩, True.intro⟩, step388762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227365 : Forces 13 101 12 [1,0,7,4,0,8,10,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320615
  decide +kernel

theorem step149111 : Forces 13 101 11 [1,0,7,4,0,8,10,6,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step227365
  decide +kernel

theorem step149112 : Forces 13 101 11 [1,0,7,4,0,8,0,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step87298 : Forces 13 101 10 [1,0,7,4,0,8,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step149108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149109⟩, True.intro⟩, True.intro⟩, step149110⟩, True.intro⟩, step149111⟩, True.intro⟩, step149112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42206 : Forces 13 101 9 [1,0,7,4,0,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87294⟩, True.intro⟩, True.intro⟩, step87295⟩, True.intro⟩, step87296⟩, True.intro⟩, step87297⟩, step87298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87299 : Forces 13 101 10 [1,0,7,4,0,0,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step87300 : Forces 13 101 10 [1,9,7,4,0,0,8,6,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32992940949c89a2948),(1,p 0x32992940949c8962948),(1,p 0x194c94a07962948),(1,p 0x2529162948)] ?_
  decide +kernel

theorem step87301 : Forces 13 101 10 [1,0,7,4,9,0,8,6,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step149113 : Forces 13 101 11 [1,0,7,4,0,9,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step149114 : Forces 13 101 11 [1,10,7,4,0,9,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step149115 : Forces 13 101 11 [1,0,7,4,10,9,8,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step320616 : Forces 13 101 13 [1,0,7,4,0,9,8,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320617 : Forces 13 101 13 [1,12,7,4,0,9,8,6,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step320618 : Forces 13 101 13 [1,0,7,4,12,9,8,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320619 : Forces 13 101 13 [1,0,7,4,0,9,8,6,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227366 : Forces 13 101 12 [1,0,7,4,0,9,8,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320617⟩, True.intro⟩, True.intro⟩, step320618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149116 : Forces 13 101 11 [1,0,7,4,0,9,8,6,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227366
  decide +kernel

theorem step320620 : Forces 13 101 13 [1,0,7,4,0,9,8,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step320621 : Forces 13 101 13 [1,12,7,4,0,9,8,6,0,10,3,2] [] Required := by
  refine collision 0 2 9 11 13 ?_
  decide +kernel

theorem step320622 : Forces 13 101 13 [1,0,7,4,12,9,8,6,0,10,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step320623 : Forces 13 101 13 [1,0,7,4,0,9,8,6,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step227367 : Forces 13 101 12 [1,0,7,4,0,9,8,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step320620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320621⟩, True.intro⟩, True.intro⟩, step320622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149117 : Forces 13 101 11 [1,0,7,4,0,9,8,6,0,10,3,2] [] Required := by
  refine advance 2 4 ?_ step227367
  decide +kernel

theorem step87302 : Forces 13 101 10 [1,0,7,4,0,9,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149114⟩, True.intro⟩, True.intro⟩, step149115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149116⟩, step149117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149118 : Forces 13 101 11 [1,0,7,4,0,0,8,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149119 : Forces 13 101 11 [1,10,7,4,0,0,8,6,9,0,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step149120 : Forces 13 101 11 [1,0,7,4,10,0,8,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step320624 : Forces 13 101 13 [1,0,7,4,0,10,8,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320625 : Forces 13 101 13 [1,12,7,4,0,10,8,6,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step320626 : Forces 13 101 13 [1,0,7,4,12,10,8,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step320627 : Forces 13 101 13 [1,0,7,4,0,10,8,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227368 : Forces 13 101 12 [1,0,7,4,0,10,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step320624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320625⟩, True.intro⟩, True.intro⟩, step320626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149121 : Forces 13 101 11 [1,0,7,4,0,10,8,6,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227368
  decide +kernel

theorem step149122 : Forces 13 101 11 [1,0,7,4,0,0,8,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87303 : Forces 13 101 10 [1,0,7,4,0,0,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149119⟩, True.intro⟩, True.intro⟩, step149120⟩, step149121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87304 : Forces 13 101 10 [1,0,7,4,0,0,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42207 : Forces 13 101 9 [1,0,7,4,0,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87300⟩, True.intro⟩, True.intro⟩, step87301⟩, step87302⟩, True.intro⟩, True.intro⟩, step87303⟩, step87304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87305 : Forces 13 101 10 [1,0,7,4,0,0,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step87306 : Forces 13 101 10 [1,9,7,4,0,0,0,6,8,0,3,2] [] Required := by
  refine priced 10001 [(870,p 0x19314918a4134cf18a40c51852882942),(434,p 0x325a924d13452902946),(435,p 0x89a294a),(870,p 0x1e318c)] ?_
  decide +kernel

theorem step87307 : Forces 13 101 10 [1,0,7,4,9,0,0,6,8,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step149123 : Forces 13 101 11 [1,0,7,4,0,9,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step149124 : Forces 13 101 11 [1,10,7,4,0,9,0,6,8,0,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step149125 : Forces 13 101 11 [1,0,7,4,10,9,0,6,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step320628 : Forces 13 101 13 [1,0,7,4,0,9,10,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320629 : Forces 13 101 13 [1,12,7,4,0,9,10,6,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step320630 : Forces 13 101 13 [1,0,7,4,12,9,10,6,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320631 : Forces 13 101 13 [1,0,7,4,0,9,10,6,8,12,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step227369 : Forces 13 101 12 [1,0,7,4,0,9,10,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320629⟩, True.intro⟩, True.intro⟩, step320630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149126 : Forces 13 101 11 [1,0,7,4,0,9,10,6,8,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227369
  decide +kernel

theorem step149127 : Forces 13 101 11 [1,0,7,4,0,9,0,6,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step87308 : Forces 13 101 10 [1,0,7,4,0,9,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step149123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149124⟩, True.intro⟩, True.intro⟩, step149125⟩, True.intro⟩, step149126⟩, True.intro⟩, True.intro⟩, step149127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149128 : Forces 13 101 11 [1,0,7,4,0,0,9,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149129 : Forces 13 101 11 [1,10,7,4,0,0,9,6,8,0,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step149130 : Forces 13 101 11 [1,0,7,4,10,0,9,6,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step320632 : Forces 13 101 13 [1,0,7,4,0,10,9,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320633 : Forces 13 101 13 [1,12,7,4,0,10,9,6,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step320634 : Forces 13 101 13 [1,0,7,4,12,10,9,6,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step320635 : Forces 13 101 13 [1,0,7,4,0,10,9,6,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227370 : Forces 13 101 12 [1,0,7,4,0,10,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320633⟩, True.intro⟩, True.intro⟩, step320634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149131 : Forces 13 101 11 [1,0,7,4,0,10,9,6,8,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227370
  decide +kernel

theorem step149132 : Forces 13 101 11 [1,0,7,4,0,0,9,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87309 : Forces 13 101 10 [1,0,7,4,0,0,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step149128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149129⟩, True.intro⟩, True.intro⟩, step149130⟩, step149131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87310 : Forces 13 101 10 [1,0,7,4,0,0,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42208 : Forces 13 101 9 [1,0,7,4,0,0,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step87305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87306⟩, True.intro⟩, True.intro⟩, step87307⟩, step87308⟩, step87309⟩, True.intro⟩, True.intro⟩, step87310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42209 : Forces 13 101 9 [1,0,7,4,0,0,0,6,0,8,3,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step19108 : Forces 13 101 8 [1,0,7,4,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42204⟩, True.intro⟩, True.intro⟩, step42205⟩, step42206⟩, step42207⟩, True.intro⟩, step42208⟩, step42209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42210 : Forces 13 101 9 [1,0,0,4,7,0,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step149133 : Forces 13 101 11 [1,8,0,4,7,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step149134 : Forces 13 101 11 [1,8,10,4,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step149135 : Forces 13 101 11 [1,8,0,4,7,10,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step320636 : Forces 13 101 13 [1,8,0,4,7,0,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step320637 : Forces 13 101 13 [1,8,12,4,7,0,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step388764 : Forces 13 101 14 [1,8,0,4,7,12,10,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388765 : Forces 13 101 14 [1,8,13,4,7,12,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step388766 : Forces 13 101 14 [1,8,0,4,7,12,10,6,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388767 : Forces 13 101 14 [1,8,0,4,7,12,10,6,0,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step320638 : Forces 13 101 13 [1,8,0,4,7,12,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step388764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388766⟩, step388767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388768 : Forces 13 101 14 [1,8,0,4,7,0,10,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388769 : Forces 13 101 14 [1,8,13,4,7,0,10,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52089062873103186)] ?_
  decide +kernel

theorem step388770 : Forces 13 101 14 [1,8,0,4,7,13,10,6,12,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step388771 : Forces 13 101 14 [1,8,0,4,7,0,10,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320639 : Forces 13 101 13 [1,8,0,4,7,0,10,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step388768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388769⟩, True.intro⟩, True.intro⟩, step388770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388772 : Forces 13 101 14 [1,8,0,4,7,0,10,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388773 : Forces 13 101 14 [1,8,13,4,7,0,10,6,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step425227 : Forces 13 101 15 [1,8,0,4,7,13,10,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425228 : Forces 13 101 15 [1,8,14,4,7,13,10,6,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step425229 : Forces 13 101 15 [1,8,0,4,7,13,10,6,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step388774 : Forces 13 101 14 [1,8,0,4,7,13,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step425227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388775 : Forces 13 101 14 [1,8,0,4,7,0,10,6,13,12,3,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step320640 : Forces 13 101 13 [1,8,0,4,7,0,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step388772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388773⟩, True.intro⟩, True.intro⟩, step388774⟩, True.intro⟩, True.intro⟩, step388775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227371 : Forces 13 101 12 [1,8,0,4,7,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320637⟩, True.intro⟩, True.intro⟩, step320638⟩, True.intro⟩, True.intro⟩, step320639⟩, step320640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149136 : Forces 13 101 11 [1,8,0,4,7,0,10,6,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227371
  decide +kernel

theorem step149137 : Forces 13 101 11 [1,8,0,4,7,0,0,6,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c8314418834518828c2),(527,p 0x19314918a41344831439882c518828c2)] ?_
  decide +kernel

theorem step320641 : Forces 13 101 13 [1,8,0,4,7,0,0,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step320642 : Forces 13 101 13 [1,8,12,4,7,0,0,6,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step320643 : Forces 13 101 13 [1,8,0,4,7,12,0,6,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step425230 : Forces 13 101 15 [1,8,0,4,7,0,12,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425231 : Forces 13 101 15 [1,8,14,4,7,0,12,6,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step448484 : Forces 13 101 17 [1,8,0,4,7,14,12,6,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448485 : Forces 13 101 17 [1,8,16,4,7,14,12,6,0,10,3,2] [] Required := by
  refine collision 0 3 3 6 25 ?_
  decide +kernel

theorem step448486 : Forces 13 101 17 [1,8,0,4,7,14,12,6,16,10,3,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step441849 : Forces 13 101 16 [1,8,0,4,7,14,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step448484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425232 : Forces 13 101 15 [1,8,0,4,7,14,12,6,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step441849
  decide +kernel

theorem step425233 : Forces 13 101 15 [1,8,0,4,7,0,12,6,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step388776 : Forces 13 101 14 [1,8,0,4,7,0,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step425230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425231⟩, True.intro⟩, True.intro⟩, step425232⟩, True.intro⟩, True.intro⟩, step425233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320644 : Forces 13 101 13 [1,8,0,4,7,0,12,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388776
  decide +kernel

theorem step320645 : Forces 13 101 13 [1,8,0,4,7,0,0,6,12,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x13447314398834518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step227372 : Forces 13 101 12 [1,8,0,4,7,0,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step320641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320642⟩, True.intro⟩, True.intro⟩, step320643⟩, step320644⟩, True.intro⟩, step320645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149138 : Forces 13 101 11 [1,8,0,4,7,0,0,6,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step227372
  decide +kernel

theorem step87311 : Forces 13 101 10 [1,8,0,4,7,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149134⟩, True.intro⟩, True.intro⟩, step149135⟩, step149136⟩, True.intro⟩, step149137⟩, step149138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42211 : Forces 13 101 9 [1,8,0,4,7,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87311
  decide +kernel

theorem step42212 : Forces 13 101 9 [1,0,8,4,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step42213 : Forces 13 101 9 [1,0,0,4,7,8,0,6,0,0,3,2] [] Required := by
  refine priced 10005 [(108,p 0x32c9894192ce612728939069a3082),(860,p 0x32c98941320e61072883906962882),(107,p 0xcaa4a5044739838a1082),(108,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step42214 : Forces 13 101 9 [1,0,0,4,7,0,8,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step42215 : Forces 13 101 9 [1,0,0,4,7,0,0,6,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42216 : Forces 13 101 9 [1,0,0,4,7,0,0,6,0,8,3,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step19109 : Forces 13 101 8 [1,0,0,4,7,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42211⟩, step42212⟩, True.intro⟩, True.intro⟩, step42213⟩, step42214⟩, True.intro⟩, step42215⟩, step42216⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
