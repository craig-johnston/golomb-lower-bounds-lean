import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5715 : Forces 13 101 7 [1,0,0,0,0,0,2,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step5716 : Forces 13 101 7 [1,6,0,0,0,0,2,0,5,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step27617 : Forces 13 101 9 [1,0,6,0,0,0,2,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step111965 : Forces 13 101 11 [1,8,6,0,0,0,2,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step111966 : Forces 13 101 11 [1,8,6,10,0,0,2,0,5,0,4,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step179683 : Forces 13 101 12 [1,8,6,0,10,0,2,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179684 : Forces 13 101 12 [1,8,6,11,10,0,2,0,5,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step267617 : Forces 13 101 13 [1,8,6,0,10,11,2,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267618 : Forces 13 101 13 [1,8,6,12,10,11,2,0,5,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267619 : Forces 13 101 13 [1,8,6,0,10,11,2,12,5,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267620 : Forces 13 101 13 [1,8,6,0,10,11,2,0,5,12,4,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step179685 : Forces 13 101 12 [1,8,6,0,10,11,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step267617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267619⟩, True.intro⟩, step267620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179686 : Forces 13 101 12 [1,8,6,0,10,0,2,11,5,0,4,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step179687 : Forces 13 101 12 [1,8,6,0,10,0,2,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111967 : Forces 13 101 11 [1,8,6,0,10,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step179683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179684⟩, True.intro⟩, step179685⟩, True.intro⟩, step179686⟩, True.intro⟩, step179687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111968 : Forces 13 101 11 [1,8,6,0,0,10,2,0,5,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e58a41842082102)] ?_
  decide +kernel

theorem step111969 : Forces 13 101 11 [1,8,6,0,0,0,2,10,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step111970 : Forces 13 101 11 [1,8,6,0,0,0,2,0,5,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step59518 : Forces 13 101 10 [1,8,6,0,0,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step111965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111966⟩, step111967⟩, step111968⟩, True.intro⟩, step111969⟩, True.intro⟩, step111970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27618 : Forces 13 101 9 [1,8,6,0,0,0,2,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59518
  decide +kernel

theorem step27619 : Forces 13 101 9 [1,0,6,8,0,0,2,0,5,0,4,3] [] Required := by
  refine priced 10004 [(97,p 0x32629264b41c9a639481ca3162882),(226,p 0x3262925ca41c9a239481ca3162882),(258,p 0x3262924c941c99e294814a3122082),(677,p 0x3262924c941c89e294814a3122082),(258,p 0x325a924c941c89e294814a3122082),(65,p 0x992838f14a50e1882)] ?_
  decide +kernel

theorem step59519 : Forces 13 101 10 [1,0,6,0,8,0,2,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179688 : Forces 13 101 12 [1,9,6,0,8,0,2,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179689 : Forces 13 101 12 [1,9,6,11,8,0,2,0,5,0,4,3] [] Required := by
  refine priced 10004 [(385,p 0x32629264c41c99262873103986),(769,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step267621 : Forces 13 101 13 [1,9,6,0,8,11,2,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267622 : Forces 13 101 13 [1,9,6,12,8,11,2,0,5,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267623 : Forces 13 101 13 [1,9,6,0,8,11,2,12,5,0,4,3] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step267624 : Forces 13 101 13 [1,9,6,0,8,11,2,0,5,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179690 : Forces 13 101 12 [1,9,6,0,8,11,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step267621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267623⟩, True.intro⟩, step267624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179691 : Forces 13 101 12 [1,9,6,0,8,0,2,11,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step179692 : Forces 13 101 12 [1,9,6,0,8,0,2,0,5,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step111971 : Forces 13 101 11 [1,9,6,0,8,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step179688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179689⟩, True.intro⟩, step179690⟩, True.intro⟩, step179691⟩, True.intro⟩, step179692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59520 : Forces 13 101 10 [1,9,6,0,8,0,2,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step111971
  decide +kernel

theorem step59521 : Forces 13 101 10 [1,0,6,9,8,0,2,0,5,0,4,3] [] Required := by
  refine priced 10002 [(124,p 0x19314932620e4c9314498824c3224082),(299,p 0x19314932620e4c831439881cc3162882),(348,p 0xc98a493250722398a18c4162882),(125,p 0x64c524992838f1cc5162882),(348,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step111972 : Forces 13 101 11 [1,0,6,0,8,9,2,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step111973 : Forces 13 101 11 [1,10,6,0,8,9,2,0,5,0,4,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step111974 : Forces 13 101 11 [1,0,6,10,8,9,2,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step111975 : Forces 13 101 11 [1,0,6,0,8,9,2,10,5,0,4,3] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step111976 : Forces 13 101 11 [1,0,6,0,8,9,2,0,5,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step59522 : Forces 13 101 10 [1,0,6,0,8,9,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step111972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111973⟩, True.intro⟩, step111974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111975⟩, True.intro⟩, step111976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59523 : Forces 13 101 10 [1,0,6,0,8,0,2,9,5,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step59524 : Forces 13 101 10 [1,0,6,0,8,0,2,0,5,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27620 : Forces 13 101 9 [1,0,6,0,8,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step59519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59520⟩, True.intro⟩, step59521⟩, True.intro⟩, step59522⟩, True.intro⟩, step59523⟩, True.intro⟩, step59524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27621 : Forces 13 101 9 [1,0,6,0,0,8,2,0,5,0,4,3] [] Required := by
  refine priced 10001 [(192,p 0x3262924c941c4a0c44f1483122082),(962,p 0x3262924c941c4a0c3cd1483122082),(192,p 0x3262924c941c420c3cb10830e1882),(385,p 0x325a924c941c420c3cb10830e1882),(384,p 0x14a50a1082)] ?_
  decide +kernel

theorem step27622 : Forces 13 101 9 [1,0,6,0,0,0,2,8,5,0,4,3] [] Required := by
  refine priced 10004 [(577,p 0x326292314818a3934cf1c83162882),(385,p 0x326292294814a39344b1483122082),(192,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step27623 : Forces 13 101 9 [1,0,6,0,0,0,2,0,5,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step12634 : Forces 13 101 8 [1,0,6,0,0,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step27617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27618⟩, True.intro⟩, step27619⟩, step27620⟩, step27621⟩, True.intro⟩, step27622⟩, True.intro⟩, step27623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5717 : Forces 13 101 7 [1,0,6,0,0,0,2,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12634
  decide +kernel

theorem step27624 : Forces 13 101 9 [1,0,0,6,0,0,2,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step111977 : Forces 13 101 11 [1,8,0,6,0,0,2,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179693 : Forces 13 101 12 [1,8,10,6,0,0,2,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step179694 : Forces 13 101 12 [1,8,10,6,11,0,2,0,5,0,4,3] [] Required := by
  refine priced 10004 [(385,p 0x32629264c41c99262873103986),(769,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step179695 : Forces 13 101 12 [1,8,10,6,0,11,2,0,5,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step179696 : Forces 13 101 12 [1,8,10,6,0,0,2,11,5,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step179697 : Forces 13 101 12 [1,8,10,6,0,0,2,0,5,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step111978 : Forces 13 101 11 [1,8,10,6,0,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step179693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179694⟩, step179695⟩, True.intro⟩, step179696⟩, True.intro⟩, step179697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111979 : Forces 13 101 11 [1,8,0,6,10,0,2,0,5,0,4,3] [] Required := by
  refine priced 9999 [(85,p 0x19314932620e4c931441883c518828c2),(339,p 0x19314932620e4c8314398834518828c2),(169,p 0x1931492a520e4c731439882c518828c2),(593,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step111980 : Forces 13 101 11 [1,8,0,6,0,10,2,0,5,0,4,3] [] Required := by
  refine priced 9997 [(370,p 0x1931492e520e25062239482c418820c2),(741,p 0x193149264a0e25061e39482c418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step111981 : Forces 13 101 11 [1,8,0,6,0,0,2,10,5,0,4,3] [] Required := by
  refine priced 10000 [(523,p 0x19314918a40c51c9a641483c518828c2),(58,p 0x19314918a40c51c9a239482c518828c2),(233,p 0xc98a48a52099e31482c418820c2),(349,p 0x64a524896294824418820c2)] ?_
  decide +kernel

theorem step111982 : Forces 13 101 11 [1,8,0,6,0,0,2,0,5,10,4,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step59525 : Forces 13 101 10 [1,8,0,6,0,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step111977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111978⟩, True.intro⟩, step111979⟩, step111980⟩, True.intro⟩, step111981⟩, True.intro⟩, step111982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27625 : Forces 13 101 9 [1,8,0,6,0,0,2,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59525
  decide +kernel

theorem step27626 : Forces 13 101 9 [1,0,8,6,0,0,2,0,5,0,4,3] [] Required := by
  refine priced 10004 [(97,p 0x32629264b41c9a639481ca3162882),(226,p 0x3262925ca41c9a239481ca3162882),(258,p 0x3262924c941c99e294814a3122082),(677,p 0x3262924c941c89e294814a3122082),(258,p 0x325a924c941c89e294814a3122082),(65,p 0x992838f14a50e1882)] ?_
  decide +kernel

theorem step27627 : Forces 13 101 9 [1,0,0,6,8,0,2,0,5,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x32629264c41c99062873107962882),(555,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step27628 : Forces 13 101 9 [1,0,0,6,0,8,2,0,5,0,4,3] [] Required := by
  refine priced 9997 [(169,p 0x32629264c41c620c4c929089e3882),(170,p 0x32629254a41c4a0c4472905922082),(1017,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step27629 : Forces 13 101 9 [1,0,0,6,0,0,2,8,5,0,4,3] [] Required := by
  refine priced 9998 [(263,p 0x326292314818a3974c92907962882),(198,p 0x326292314818a3934c82907962882),(328,p 0x326292314818a3934472905962882),(132,p 0x731848a1082),(1711,p 0x38a1082)] ?_
  decide +kernel

theorem step27630 : Forces 13 101 9 [1,0,0,6,0,0,2,0,5,8,4,3] [] Required := by
  refine priced 10002 [(357,p 0xc9683913c72905922082),(476,p 0x99283913c62905922082),(477,p 0x992838f3c62904922082),(119,p 0x992838f3c629048e1882),(833,p 0x890838f2c529038a1082)] ?_
  decide +kernel

theorem step12635 : Forces 13 101 8 [1,0,0,6,0,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step27624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27625⟩, step27626⟩, True.intro⟩, step27627⟩, step27628⟩, True.intro⟩, step27629⟩, True.intro⟩, step27630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5718 : Forces 13 101 7 [1,0,0,6,0,0,2,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12635
  decide +kernel

theorem step27631 : Forces 13 101 9 [1,0,0,0,6,0,2,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step111983 : Forces 13 101 11 [1,8,0,0,6,0,2,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179698 : Forces 13 101 12 [1,8,10,0,6,0,2,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267625 : Forces 13 101 13 [1,8,10,11,6,0,2,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267626 : Forces 13 101 13 [1,8,10,11,6,12,2,0,5,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step267627 : Forces 13 101 13 [1,8,10,11,6,0,2,12,5,0,4,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step267628 : Forces 13 101 13 [1,8,10,11,6,0,2,0,5,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step179699 : Forces 13 101 12 [1,8,10,11,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step267625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267626⟩, True.intro⟩, step267627⟩, True.intro⟩, step267628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179700 : Forces 13 101 12 [1,8,10,0,6,11,2,0,5,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step179701 : Forces 13 101 12 [1,8,10,0,6,0,2,11,5,0,4,3] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step179702 : Forces 13 101 12 [1,8,10,0,6,0,2,0,5,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step111984 : Forces 13 101 11 [1,8,10,0,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step179698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179699⟩, True.intro⟩, step179700⟩, True.intro⟩, step179701⟩, True.intro⟩, step179702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179703 : Forces 13 101 12 [1,8,0,10,6,0,2,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267629 : Forces 13 101 13 [1,8,11,10,6,0,2,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267630 : Forces 13 101 13 [1,8,11,10,6,12,2,0,5,0,4,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step267631 : Forces 13 101 13 [1,8,11,10,6,0,2,12,5,0,4,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step267632 : Forces 13 101 13 [1,8,11,10,6,0,2,0,5,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step179704 : Forces 13 101 12 [1,8,11,10,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step267629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267630⟩, True.intro⟩, step267631⟩, True.intro⟩, step267632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179705 : Forces 13 101 12 [1,8,0,10,6,11,2,0,5,0,4,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a49931071483094144a083c718838c2),(541,p 0x3262924c941c420c2c418820c2),(540,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step179706 : Forces 13 101 12 [1,8,0,10,6,0,2,11,5,0,4,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step179707 : Forces 13 101 12 [1,8,0,10,6,0,2,0,5,11,4,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step111985 : Forces 13 101 11 [1,8,0,10,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step179703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179704⟩, True.intro⟩, True.intro⟩, step179705⟩, True.intro⟩, step179706⟩, True.intro⟩, step179707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179708 : Forces 13 101 12 [1,8,0,0,6,10,2,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step357242 : Forces 13 101 14 [1,8,11,0,6,10,2,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step357243 : Forces 13 101 14 [1,8,11,13,6,10,2,0,5,0,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step357244 : Forces 13 101 14 [1,8,11,0,6,10,2,13,5,0,4,3] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step357245 : Forces 13 101 14 [1,8,11,0,6,10,2,0,5,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step267633 : Forces 13 101 13 [1,8,11,0,6,10,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step357242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357244⟩, True.intro⟩, step357245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179709 : Forces 13 101 12 [1,8,11,0,6,10,2,0,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267633
  decide +kernel

theorem step179710 : Forces 13 101 12 [1,8,0,11,6,10,2,0,5,0,4,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a49931071483094144a083c718838c2),(541,p 0x3262924c941c420c2c418820c2),(540,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step179711 : Forces 13 101 12 [1,8,0,0,6,10,2,11,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step179712 : Forces 13 101 12 [1,8,0,0,6,10,2,0,5,11,4,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step111986 : Forces 13 101 11 [1,8,0,0,6,10,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step179708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179709⟩, step179710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179711⟩, True.intro⟩, step179712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111987 : Forces 13 101 11 [1,8,0,0,6,0,2,10,5,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step111988 : Forces 13 101 11 [1,8,0,0,6,0,2,0,5,10,4,3] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59526 : Forces 13 101 10 [1,8,0,0,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step111983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111984⟩, step111985⟩, True.intro⟩, step111986⟩, True.intro⟩, step111987⟩, True.intro⟩, step111988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27632 : Forces 13 101 9 [1,8,0,0,6,0,2,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59526
  decide +kernel

theorem step59527 : Forces 13 101 10 [1,0,8,0,6,0,2,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179713 : Forces 13 101 12 [1,9,8,0,6,0,2,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179714 : Forces 13 101 12 [1,9,8,11,6,0,2,0,5,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step179715 : Forces 13 101 12 [1,9,8,0,6,11,2,0,5,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step179716 : Forces 13 101 12 [1,9,8,0,6,0,2,11,5,0,4,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step179717 : Forces 13 101 12 [1,9,8,0,6,0,2,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step111989 : Forces 13 101 11 [1,9,8,0,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step179713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179714⟩, True.intro⟩, step179715⟩, True.intro⟩, step179716⟩, True.intro⟩, step179717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59528 : Forces 13 101 10 [1,9,8,0,6,0,2,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step111989
  decide +kernel

theorem step59529 : Forces 13 101 10 [1,0,8,9,6,0,2,0,5,0,4,3] [] Required := by
  refine priced 10002 [(124,p 0x19314932620e4c9314498824c3224082),(299,p 0x19314932620e4c831439881cc3162882),(348,p 0xc98a493250722398a18c4162882),(125,p 0x64c524992838f1cc5162882),(348,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step59530 : Forces 13 101 10 [1,0,8,0,6,9,2,0,5,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x1931492a520e250612828f1c83162882),(2,p 0xc98a493250710830b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step59531 : Forces 13 101 10 [1,0,8,0,6,0,2,9,5,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step59532 : Forces 13 101 10 [1,0,8,0,6,0,2,0,5,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27633 : Forces 13 101 9 [1,0,8,0,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step59527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59528⟩, True.intro⟩, step59529⟩, True.intro⟩, step59530⟩, True.intro⟩, step59531⟩, True.intro⟩, step59532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27634 : Forces 13 101 9 [1,0,0,8,6,0,2,0,5,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x32629264c41c99062873107962882),(555,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step27635 : Forces 13 101 9 [1,0,0,0,6,8,2,0,5,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x32629264c41c620c31052679e3882),(952,p 0x193149264a0e21061e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step27636 : Forces 13 101 9 [1,0,0,0,6,0,2,8,5,0,4,3] [] Required := by
  refine priced 10001 [(169,p 0x326292314818a3992cc52689e3882),(594,p 0x326292314818a39324c51e5962882),(1610,p 0x38a1082)] ?_
  decide +kernel

theorem step27637 : Forces 13 101 9 [1,0,0,0,6,0,2,0,5,8,4,3] [] Required := by
  refine priced 10000 [(270,p 0xc9883911cc51e6962882),(135,p 0xb9683911cc51e5962882),(406,p 0x99283911cc51e58e1882),(135,p 0x992838f1cc51e58e1882),(1081,p 0x990838f18c51638e1882),(135,p 0x1638a1082)] ?_
  decide +kernel

theorem step12636 : Forces 13 101 8 [1,0,0,0,6,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step27631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27632⟩, step27633⟩, step27634⟩, True.intro⟩, step27635⟩, True.intro⟩, step27636⟩, True.intro⟩, step27637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5719 : Forces 13 101 7 [1,0,0,0,6,0,2,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12636
  decide +kernel

theorem step5720 : Forces 13 101 7 [1,0,0,0,0,6,2,0,5,0,4,3] [] Required := by
  refine priced 50 [(2,p 0x64c524a92838941889e5922082),(4,p 0x64c524992838941879a4922082),(1,p 0x64c524992838841879a4922082),(1,p 0x64c524992838841879a48e1882),(2,p 0x629438a1082)] ?_
  decide +kernel

theorem step5721 : Forces 13 101 7 [1,0,0,0,0,0,2,6,5,0,4,3] [] Required := by
  refine priced 10004 [(186,p 0x64c52462903147329a67962882),(143,p 0x64c524629031472689e5962882),(414,p 0x32629231482689e5962882),(143,p 0x3262923148267965922082),(485,p 0x294a1e59248e1882)] ?_
  decide +kernel

theorem step5722 : Forces 13 101 7 [1,0,0,0,0,0,2,0,5,6,4,3] [] Required := by
  refine priced 10000 [(294,p 0x1931072a79e5922082),(235,p 0x1525071e79658e1882),(353,p 0x1325071e79658e1882),(236,p 0x1325071e69648e1882),(647,p 0x1321071e69648e1882),(235,p 0x1321071e59648a1082),(59,p 0x1e59648a1082),(882,p 0x1e59638a1082)] ?_
  decide +kernel

theorem step2160 : Forces 13 101 6 [1,0,0,0,0,0,2,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step5715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5716⟩, step5717⟩, step5718⟩, step5719⟩, step5720⟩, True.intro⟩, step5721⟩, True.intro⟩, step5722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5723 : Forces 13 101 7 [1,0,0,0,0,0,2,0,0,5,4,3] [6] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step5724 : Forces 13 101 7 [1,6,0,0,0,0,2,0,0,5,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5725 : Forces 13 101 7 [1,0,6,0,0,0,2,0,0,5,4,3] [] Required := by
  refine priced 10000 [(392,p 0x32c98839344f1c83162882),(294,p 0x3299283913cb1483122082),(294,p 0x3299283913cb14830e1882),(393,p 0x2a890838f3cb10830e1882),(588,p 0x26890838f2c910830e1882)] ?_
  decide +kernel

theorem step5726 : Forces 13 101 7 [1,0,0,6,0,0,2,0,0,5,4,3] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step27638 : Forces 13 101 9 [1,0,0,0,6,0,2,0,0,5,4,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step27639 : Forces 13 101 9 [1,8,0,0,6,0,2,0,0,5,4,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step27640 : Forces 13 101 9 [1,0,8,0,6,0,2,0,0,5,4,3] [] Required := by
  refine priced 16 [(1,p 0x1964c41c890628f1483162882),(2,p 0x1544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step27641 : Forces 13 101 9 [1,0,0,8,6,0,2,0,0,5,4,3] [] Required := by
  refine priced 10003 [(667,p 0x1964b41c89062873106962882),(666,p 0xba2420e3c731448e1882),(667,p 0x26890838731838a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step27642 : Forces 13 101 9 [1,0,0,0,6,8,2,0,0,5,4,3] [] Required := by
  refine priced 2 [(1,p 0x4d121071638a1082)] ?_
  decide +kernel

theorem step27643 : Forces 13 101 9 [1,0,0,0,6,0,2,8,0,5,4,3] [] Required := by
  refine priced 33 [(2,p 0x19312818939320c5226962882),(1,p 0x19292812939120c51658e1882),(5,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step27644 : Forces 13 101 9 [1,0,0,0,6,0,2,0,8,5,4,3] [] Required := by
  refine priced 10000 [(270,p 0xc9883911cc51e6962882),(135,p 0xb9683911cc51e5962882),(406,p 0x99283911cc51e58e1882),(135,p 0x992838f1cc51e58e1882),(1081,p 0x990838f18c51638e1882),(135,p 0x1638a1082)] ?_
  decide +kernel

theorem step12637 : Forces 13 101 8 [1,0,0,0,6,0,2,0,0,5,4,3] [] Required := by
  refine splitGap ?_ step27638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27639⟩, step27640⟩, step27641⟩, True.intro⟩, step27642⟩, True.intro⟩, step27643⟩, step27644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5727 : Forces 13 101 7 [1,0,0,0,6,0,2,0,0,5,4,3] [] Required := by
  refine advance 10 12 ?_ step12637
  decide +kernel

theorem step5728 : Forces 13 101 7 [1,0,0,0,0,6,2,0,0,5,4,3] [] Required := by
  refine priced 10001 [(351,p 0x32c96838a41889e7922082),(88,p 0x32992838841879a4922082),(1140,p 0x32890838841879a48e1882),(175,p 0x2a890838841869248e1882),(1053,p 0x21081238a1082)] ?_
  decide +kernel

theorem step5729 : Forces 13 101 7 [1,0,0,0,0,0,2,6,0,5,4,3] [] Required := by
  refine priced 10001 [(157,p 0x326250312732aa27962882),(45,p 0x3262503127329a25962882),(448,p 0x32625031272689e5962882),(45,p 0x32625031272689e5922082),(2265,p 0x1a59238a1082)] ?_
  decide +kernel

theorem step5730 : Forces 13 101 7 [1,0,0,0,0,0,2,0,6,5,4,3] [] Required := by
  refine priced 10000 [(294,p 0x1931072a79e5922082),(235,p 0x1525071e79658e1882),(353,p 0x1325071e79658e1882),(236,p 0x1325071e69648e1882),(647,p 0x1321071e69648e1882),(235,p 0x1321071e59648a1082),(59,p 0x1e59648a1082),(882,p 0x1e59638a1082)] ?_
  decide +kernel

theorem step2161 : Forces 13 101 6 [1,0,0,0,0,0,2,0,0,5,4,3] [] Required := by
  refine splitGap ?_ step5723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5724⟩, step5725⟩, step5726⟩, step5727⟩, step5728⟩, True.intro⟩, step5729⟩, step5730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136 : Forces 13 101 4 [1,0,0,0,0,0,0,2,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x1965964c4a09a689e5962882),(1,p 0x196596494a09a279a4922082),(1,p 0x196594c94a089e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2162 : Forces 13 101 6 [1,3,0,0,0,0,0,2,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb262504d344f2c518828c2),(1,p 0xcb2cb24a504d13cd24418820c2),(1,p 0xcb2ca64a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step2163 : Forces 13 101 6 [1,3,5,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10002 [(411,p 0x65965931282a9a268c41852082902),(222,p 0x6596593128269a268c41852082902),(126,p 0x6596592d28268a268a41852082902),(159,p 0x6596572928268a258a41852082902),(601,p 0x196594c94a08a26922106),(32,p 0x196594c94a089a5922106),(31,p 0x6595494a489a294a),(665,p 0x325ad6)] ?_
  decide +kernel

theorem step2164 : Forces 13 101 6 [1,3,0,5,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 9998 [(357,p 0x65965931282eaa2414834618830c2),(357,p 0x65965931282a9a2394834518828c2),(179,p 0x65965729282289a314824418820c2),(178,p 0x659655252822896294824418820c2),(358,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step2165 : Forces 13 101 6 [1,3,0,0,5,0,0,2,0,0,0,0] [] Required := by
  refine priced 99 [(3,p 0x65965931282e992629134618830c2),(1,p 0x65965931282a992628d2c518828c2),(4,p 0x6596592d282a890628d2c518828c2),(6,p 0x65965325282278c628b1c318818c2),(2,p 0x195ca528318c),(10,p 0x325ad6)] ?_
  decide +kernel

theorem step2166 : Forces 13 101 6 [1,3,0,0,0,5,0,2,0,0,0,0] [] Required := by
  refine priced 10000 [(167,p 0x65965931282e51cc4d134618830c2),(333,p 0x65965931282a51cc44f34618830c2),(167,p 0x65965729282641cc3cd24418820c2),(333,p 0x65965729282241cc3cd24418820c2),(333,p 0x65965525282241cc3491c318818c2),(2000,p 0x325ad6)] ?_
  decide +kernel

theorem step2167 : Forces 13 101 6 [1,3,0,0,0,0,5,2,0,0,0,0] [] Required := by
  refine priced 10004 [(556,p 0x65965931281693934512c518828c2),(555,p 0x65965525281293913cb24418820c2),(556,p 0x32cb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step2168 : Forces 13 101 6 [1,3,0,0,0,0,0,2,5,0,0,0] [] Required := by
  refine priced 10003 [(400,p 0x65964c52462905534cf34518828c2),(89,p 0x65964c52462904d344f2c518828c2),(400,p 0x65964c52462904d344d2c518828c2),(44,p 0x65964c5245a904d33cb24418820c2),(89,p 0x65964b52452904d33c924418820c2),(45,p 0x65964b52452904d134924418820c2),(89,p 0x6595cb52452904d134924418820c2)] ?_
  decide +kernel

theorem step2169 : Forces 13 101 6 [1,3,0,0,0,0,0,2,0,5,0,0] [] Required := by
  refine priced 10001 [(96,p 0x659316a3262505d545134618830c2),(289,p 0x659316a3262505d345134618830c2),(96,p 0x659316a3262505d345134518828c2),(144,p 0x659316a32625055144d2c518828c2),(673,p 0x659316a2a525045134b24318818c2),(144,p 0xcb262d444d2c91c318818c2),(1250,p 0x325ad6)] ?_
  decide +kernel

end Pure13L101
