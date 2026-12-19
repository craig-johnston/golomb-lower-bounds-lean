import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46255 : Forces 13 101 9 [3,1,0,0,7,5,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step46256 : Forces 13 101 9 [3,1,8,0,7,5,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46257 : Forces 13 101 9 [3,1,0,8,7,5,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0x659659290714830941442083c718838c2),(834,p 0x196594c941c420c24418820c2),(1166,p 0x64a5284210)] ?_
  decide +kernel

theorem step46258 : Forces 13 101 9 [3,1,0,0,7,5,6,8,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step94889 : Forces 13 101 10 [3,1,0,0,7,5,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94890 : Forces 13 101 10 [3,1,9,0,7,5,6,0,8,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290714830941478c41862083102),(715,p 0x32a94a4884202108),(714,p 0x325294)] ?_
  decide +kernel

theorem step94891 : Forces 13 101 10 [3,1,0,9,7,5,6,0,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step94892 : Forces 13 101 10 [3,1,0,0,7,5,6,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step94893 : Forces 13 101 10 [3,1,0,0,7,5,6,0,8,9,0,2] [] Required := by
  refine priced 10002 [(342,p 0x3262d4316932620e29061482933c718838c2),(85,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x64c5a8990838d1c318818c2),(513,p 0x64c5a8990838b1c318818c2),(513,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step94894 : Forces 13 101 10 [3,1,0,0,7,5,6,0,8,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46259 : Forces 13 101 9 [3,1,0,0,7,5,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step94889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94890⟩, step94891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94892⟩, True.intro⟩, step94893⟩, step94894⟩, True.intro⟩
  decide +kernel

theorem step46260 : Forces 13 101 9 [3,1,0,0,7,5,6,0,0,8,0,2] [] Required := by
  refine priced 101 [(4,p 0x64c5a8cb2620e29061482913c718830c2),(1,p 0x19316a2e990838d1c318818c2),(5,p 0x19316a2a990838d1c318818c2),(1,p 0x19316a2a890838d1c318818c2),(5,p 0x19316a2a890838b1c318818c2),(3,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step94895 : Forces 13 101 10 [3,1,0,0,7,5,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step94896 : Forces 13 101 10 [3,1,9,0,7,5,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94897 : Forces 13 101 10 [3,1,0,9,7,5,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x196552507128308414420834618830c2),(555,p 0x6594c941c420c24418820c2),(2222,p 0xaa64210)] ?_
  decide +kernel

theorem step94898 : Forces 13 101 10 [3,1,0,0,7,5,6,9,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step398505 : Forces 13 101 14 [3,1,0,0,7,5,6,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step398506 : Forces 13 101 14 [3,1,13,0,7,5,6,0,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step398507 : Forces 13 101 14 [3,1,0,13,7,5,6,0,9,0,8,2] [] Required := by
  refine priced 14 [(1,p 0xc98a499290714830941442083c718830c2)] ?_
  decide +kernel

theorem step398508 : Forces 13 101 14 [3,1,0,0,7,5,6,13,9,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step430058 : Forces 13 101 15 [3,1,0,0,7,5,6,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step430059 : Forces 13 101 15 [3,1,14,0,7,5,6,0,9,13,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step430060 : Forces 13 101 15 [3,1,0,14,7,5,6,0,9,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step430061 : Forces 13 101 15 [3,1,0,0,7,5,6,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step398509 : Forces 13 101 14 [3,1,0,0,7,5,6,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step430058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430059⟩, step430060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339124 : Forces 13 101 13 [3,1,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step398505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398506⟩, step398507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398508⟩, True.intro⟩, step398509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243282 : Forces 13 101 12 [3,1,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step339124
  decide +kernel

theorem step159258 : Forces 13 101 11 [3,1,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step243282
  decide +kernel

theorem step94899 : Forces 13 101 10 [3,1,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159258
  decide +kernel

theorem step94900 : Forces 13 101 10 [3,1,0,0,7,5,6,0,0,9,8,2] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step46261 : Forces 13 101 9 [3,1,0,0,7,5,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94896⟩, step94897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94898⟩, step94899⟩, step94900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20310 : Forces 13 101 8 [3,1,0,0,7,5,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46256⟩, step46257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46258⟩, step46259⟩, step46260⟩, step46261⟩, True.intro⟩
  decide +kernel

theorem step46262 : Forces 13 101 9 [3,1,0,0,0,5,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step46263 : Forces 13 101 9 [3,1,8,0,0,5,6,7,0,0,0,2] [] Required := by
  refine priced 9998 [(46,p 0x65964c4a0624e31262a89041882084102),(463,p 0x65954a4a04a4e25261e58841842082102),(834,p 0x32caa4a5025271e58841842082102),(463,p 0x19655252812938f24420c2104),(1203,p 0x65525291a2108)] ?_
  decide +kernel

theorem step46264 : Forces 13 101 9 [3,1,0,8,0,5,6,7,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x325294)] ?_
  decide +kernel

theorem step46265 : Forces 13 101 9 [3,1,0,0,8,5,6,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step46266 : Forces 13 101 9 [3,1,0,0,0,5,6,7,8,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step94901 : Forces 13 101 10 [3,1,0,0,0,5,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step94902 : Forces 13 101 10 [3,1,9,0,0,5,6,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step159259 : Forces 13 101 11 [3,1,0,9,0,5,6,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159260 : Forces 13 101 11 [3,1,10,9,0,5,6,7,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159261 : Forces 13 101 11 [3,1,0,9,10,5,6,7,0,8,0,2] [] Required := by
  refine priced 9999 [(86,p 0x19316a326250312718930c4944a4844818840c2),(29,p 0x19316a32625031271893094944a4844818840c2),(86,p 0xc98b519312818938c4984a4a3c718838c2),(891,p 0x3262d46494a04a4e24418820c2),(431,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step159262 : Forces 13 101 11 [3,1,0,9,0,5,6,7,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step159263 : Forces 13 101 11 [3,1,0,9,0,5,6,7,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step94903 : Forces 13 101 10 [3,1,0,9,0,5,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step159259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159260⟩, True.intro⟩, step159261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159262⟩, True.intro⟩, step159263⟩, True.intro⟩
  decide +kernel

theorem step94904 : Forces 13 101 10 [3,1,0,0,9,5,6,7,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94905 : Forces 13 101 10 [3,1,0,0,0,5,6,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step94906 : Forces 13 101 10 [3,1,0,0,0,5,6,7,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46267 : Forces 13 101 9 [3,1,0,0,0,5,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step94901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94902⟩, step94903⟩, step94904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94905⟩, True.intro⟩, step94906⟩, True.intro⟩
  decide +kernel

theorem step94907 : Forces 13 101 10 [3,1,0,0,0,5,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step94908 : Forces 13 101 10 [3,1,9,0,0,5,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step339125 : Forces 13 101 13 [3,1,0,9,0,5,6,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step339126 : Forces 13 101 13 [3,1,12,9,0,5,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step339127 : Forces 13 101 13 [3,1,0,9,12,5,6,7,0,0,8,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(625,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step339128 : Forces 13 101 13 [3,1,0,9,0,5,6,7,12,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step430062 : Forces 13 101 15 [3,1,0,9,0,5,6,7,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430063 : Forces 13 101 15 [3,1,14,9,0,5,6,7,0,12,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step430064 : Forces 13 101 15 [3,1,0,9,14,5,6,7,0,12,8,2] [] Required := by
  refine priced 10002 [(1111,p 0xb94940949c4a4c24418820c2),(556,p 0x5494a04a4e24418820c2)] ?_
  decide +kernel

theorem step443584 : Forces 13 101 16 [3,1,0,9,0,5,6,7,14,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443585 : Forces 13 101 16 [3,1,15,9,0,5,6,7,14,12,8,2] [] Required := by
  refine priced 4 [(1,p 0x1e2948)] ?_
  decide +kernel

theorem step443586 : Forces 13 101 16 [3,1,0,9,15,5,6,7,14,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step430065 : Forces 13 101 15 [3,1,0,9,0,5,6,7,14,12,8,2] [] Required := by
  refine splitGap ?_ step443584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443585⟩, True.intro⟩, step443586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398510 : Forces 13 101 14 [3,1,0,9,0,5,6,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step430062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430063⟩, True.intro⟩, step430064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339129 : Forces 13 101 13 [3,1,0,9,0,5,6,7,0,12,8,2] [] Required := by
  refine advance 6 8 ?_ step398510
  decide +kernel

theorem step243283 : Forces 13 101 12 [3,1,0,9,0,5,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step339125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339126⟩, True.intro⟩, step339127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339128⟩, step339129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159264 : Forces 13 101 11 [3,1,0,9,0,5,6,7,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step243283
  decide +kernel

theorem step94909 : Forces 13 101 10 [3,1,0,9,0,5,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159264
  decide +kernel

theorem step94910 : Forces 13 101 10 [3,1,0,0,9,5,6,7,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step94911 : Forces 13 101 10 [3,1,0,0,0,5,6,7,9,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40b51c528c4d134618830c2),(889,p 0x64c524529044d24418820c2),(222,p 0x325a923cd24418820c2),(223,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step94912 : Forces 13 101 10 [3,1,0,0,0,5,6,7,0,9,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a5034b1c318818c2),(1666,p 0x264a503491c318818c2),(1667,p 0x2529162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step46268 : Forces 13 101 9 [3,1,0,0,0,5,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step94907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94908⟩, step94909⟩, step94910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94911⟩, step94912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20311 : Forces 13 101 8 [3,1,0,0,0,5,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46263⟩, step46264⟩, step46265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46266⟩, step46267⟩, step46268⟩, True.intro⟩
  decide +kernel

theorem step46269 : Forces 13 101 9 [3,1,0,0,0,5,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step46270 : Forces 13 101 9 [3,1,8,0,0,5,6,0,7,0,0,2] [] Required := by
  refine priced 10001 [(256,p 0x659314932520e29062678e41872083102),(513,p 0x65931492a4a0e25061e68841842082102),(257,p 0x6592d49264a0e21061e58841842082102),(512,p 0xcaa529221081a2108),(1283,p 0x3252942108162108)] ?_
  decide +kernel

theorem step46271 : Forces 13 101 9 [3,1,0,8,0,5,6,0,7,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94913 : Forces 13 101 10 [3,1,0,0,8,5,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94914 : Forces 13 101 10 [3,1,9,0,8,5,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step94915 : Forces 13 101 10 [3,1,0,9,8,5,6,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step94916 : Forces 13 101 10 [3,1,0,0,8,5,6,9,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step159265 : Forces 13 101 11 [3,1,0,0,8,5,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step159266 : Forces 13 101 11 [3,1,10,0,8,5,6,0,7,9,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159267 : Forces 13 101 11 [3,1,0,10,8,5,6,0,7,9,0,2] [] Required := by
  refine priced 10001 [(435,p 0xc98b50c5a4c9483894184a0a34618828c2),(217,p 0x64c5a862d254941c4a0c2c518820c2),(218,p 0x64c5a862d254941c4a0c24418820c2),(434,p 0x3262d43169264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step159268 : Forces 13 101 11 [3,1,0,0,8,5,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step159269 : Forces 13 101 11 [3,1,0,0,8,5,6,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step94917 : Forces 13 101 10 [3,1,0,0,8,5,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step159265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159266⟩, step159267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159268⟩, True.intro⟩, True.intro⟩, step159269⟩, True.intro⟩
  decide +kernel

theorem step94918 : Forces 13 101 10 [3,1,0,0,8,5,6,0,7,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46272 : Forces 13 101 9 [3,1,0,0,8,5,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step94913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94914⟩, step94915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94916⟩, True.intro⟩, step94917⟩, step94918⟩, True.intro⟩
  decide +kernel

theorem step46273 : Forces 13 101 9 [3,1,0,0,0,5,6,8,7,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step94919 : Forces 13 101 10 [3,1,0,0,0,5,6,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step94920 : Forces 13 101 10 [3,1,9,0,0,5,6,0,7,8,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step94921 : Forces 13 101 10 [3,1,0,9,0,5,6,0,7,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step159270 : Forces 13 101 11 [3,1,0,0,9,5,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step159271 : Forces 13 101 11 [3,1,10,0,9,5,6,0,7,8,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159272 : Forces 13 101 11 [3,1,0,10,9,5,6,0,7,8,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step159273 : Forces 13 101 11 [3,1,0,0,9,5,6,10,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step159274 : Forces 13 101 11 [3,1,0,0,9,5,6,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step94922 : Forces 13 101 10 [3,1,0,0,9,5,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step159270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159271⟩, step159272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159273⟩, True.intro⟩, True.intro⟩, step159274⟩, True.intro⟩
  decide +kernel

theorem step94923 : Forces 13 101 10 [3,1,0,0,0,5,6,9,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step94924 : Forces 13 101 10 [3,1,0,0,0,5,6,0,7,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46274 : Forces 13 101 9 [3,1,0,0,0,5,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step94919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94920⟩, step94921⟩, step94922⟩, True.intro⟩, True.intro⟩, step94923⟩, True.intro⟩, True.intro⟩, step94924⟩, True.intro⟩
  decide +kernel

theorem step94925 : Forces 13 101 10 [3,1,0,0,0,5,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step94926 : Forces 13 101 10 [3,1,9,0,0,5,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94927 : Forces 13 101 10 [3,1,0,9,0,5,6,0,7,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step339130 : Forces 13 101 13 [3,1,0,0,9,5,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step339131 : Forces 13 101 13 [3,1,12,0,9,5,6,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step398511 : Forces 13 101 14 [3,1,0,12,9,5,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398512 : Forces 13 101 14 [3,1,13,12,9,5,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step398513 : Forces 13 101 14 [3,1,0,12,9,5,6,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step398514 : Forces 13 101 14 [3,1,0,12,9,5,6,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step339132 : Forces 13 101 13 [3,1,0,12,9,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step398511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398513⟩, True.intro⟩, step398514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339133 : Forces 13 101 13 [3,1,0,0,9,5,6,12,7,0,8,2] [] Required := by
  refine priced 9999 [(476,p 0xc98a48c520628e314614a2933c718838c2),(476,p 0xc94a48b1c318818c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step339134 : Forces 13 101 13 [3,1,0,0,9,5,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step243284 : Forces 13 101 12 [3,1,0,0,9,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step339130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339131⟩, step339132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339133⟩, True.intro⟩, step339134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159275 : Forces 13 101 11 [3,1,0,0,9,5,6,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step243284
  decide +kernel

theorem step94928 : Forces 13 101 10 [3,1,0,0,9,5,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159275
  decide +kernel

theorem step94929 : Forces 13 101 10 [3,1,0,0,0,5,6,9,7,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40b51c528c4d134618830c2),(889,p 0x64c524529044d24418820c2),(222,p 0x325a923cd24418820c2),(223,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step94930 : Forces 13 101 10 [3,1,0,0,0,5,6,0,7,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46275 : Forces 13 101 9 [3,1,0,0,0,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step94925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94926⟩, step94927⟩, step94928⟩, True.intro⟩, True.intro⟩, step94929⟩, True.intro⟩, step94930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20312 : Forces 13 101 8 [3,1,0,0,0,5,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46270⟩, step46271⟩, step46272⟩, True.intro⟩, True.intro⟩, step46273⟩, True.intro⟩, step46274⟩, step46275⟩, True.intro⟩
  decide +kernel

theorem step46276 : Forces 13 101 9 [3,1,0,0,0,5,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step46277 : Forces 13 101 9 [3,1,8,0,0,5,6,0,0,7,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8caa520e29062278c41862082902),(833,p 0x64c5a8aa6420e21061e48841842082102),(833,p 0x325ad455121071a2108),(834,p 0x18b5932108162108)] ?_
  decide +kernel

theorem step94931 : Forces 13 101 10 [3,1,0,8,0,5,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94932 : Forces 13 101 10 [3,1,9,8,0,5,6,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step94933 : Forces 13 101 10 [3,1,0,8,9,5,6,0,0,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d4659290714830941442083c718838c2),(2,p 0x19316a32a928388418420a24418820c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step159276 : Forces 13 101 11 [3,1,0,8,0,5,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159277 : Forces 13 101 11 [3,1,10,8,0,5,6,9,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159278 : Forces 13 101 11 [3,1,0,8,10,5,6,9,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159279 : Forces 13 101 11 [3,1,0,8,0,5,6,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step398515 : Forces 13 101 14 [3,1,0,8,0,5,6,9,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398516 : Forces 13 101 14 [3,1,13,8,0,5,6,9,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430066 : Forces 13 101 15 [3,1,0,8,13,5,6,9,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430067 : Forces 13 101 15 [3,1,14,8,13,5,6,9,0,7,10,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step430068 : Forces 13 101 15 [3,1,0,8,13,5,6,9,14,7,10,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step398517 : Forces 13 101 14 [3,1,0,8,13,5,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step430066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398518 : Forces 13 101 14 [3,1,0,8,0,5,6,9,13,7,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step339135 : Forces 13 101 13 [3,1,0,8,0,5,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step398515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398516⟩, True.intro⟩, step398517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243285 : Forces 13 101 12 [3,1,0,8,0,5,6,9,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step339135
  decide +kernel

theorem step159280 : Forces 13 101 11 [3,1,0,8,0,5,6,9,0,7,10,2] [] Required := by
  refine advance 5 7 ?_ step243285
  decide +kernel

theorem step94934 : Forces 13 101 10 [3,1,0,8,0,5,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step159276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159277⟩, True.intro⟩, step159278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159279⟩, True.intro⟩, step159280⟩, True.intro⟩
  decide +kernel

theorem step94935 : Forces 13 101 10 [3,1,0,8,0,5,6,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94936 : Forces 13 101 10 [3,1,0,8,0,5,6,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46278 : Forces 13 101 9 [3,1,0,8,0,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step94931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94932⟩, True.intro⟩, step94933⟩, True.intro⟩, True.intro⟩, step94934⟩, step94935⟩, True.intro⟩, step94936⟩, True.intro⟩
  decide +kernel

theorem step46279 : Forces 13 101 9 [3,1,0,0,8,5,6,0,0,7,0,2] [] Required := by
  refine priced 101 [(4,p 0x64c5a8cb2620e29061482913c718830c2),(1,p 0x19316a2e990838d1c318818c2),(5,p 0x19316a2a990838d1c318818c2),(1,p 0x19316a2a890838d1c318818c2),(5,p 0x19316a2a890838b1c318818c2),(3,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step94937 : Forces 13 101 10 [3,1,0,0,0,5,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step94938 : Forces 13 101 10 [3,1,9,0,0,5,6,8,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step159281 : Forces 13 101 11 [3,1,0,9,0,5,6,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159282 : Forces 13 101 11 [3,1,10,9,0,5,6,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step159283 : Forces 13 101 11 [3,1,0,9,10,5,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step159284 : Forces 13 101 11 [3,1,0,9,0,5,6,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159285 : Forces 13 101 11 [3,1,0,9,0,5,6,8,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step94939 : Forces 13 101 10 [3,1,0,9,0,5,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step159281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159282⟩, True.intro⟩, step159283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159284⟩, True.intro⟩, step159285⟩, True.intro⟩
  decide +kernel

theorem step94940 : Forces 13 101 10 [3,1,0,0,9,5,6,8,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step94941 : Forces 13 101 10 [3,1,0,0,0,5,6,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step94942 : Forces 13 101 10 [3,1,0,0,0,5,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46280 : Forces 13 101 9 [3,1,0,0,0,5,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step94937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94938⟩, step94939⟩, step94940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94941⟩, True.intro⟩, step94942⟩, True.intro⟩
  decide +kernel

theorem step94943 : Forces 13 101 10 [3,1,0,0,0,5,6,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step94944 : Forces 13 101 10 [3,1,9,0,0,5,6,0,8,7,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step94945 : Forces 13 101 10 [3,1,0,9,0,5,6,0,8,7,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step159286 : Forces 13 101 11 [3,1,0,0,9,5,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step159287 : Forces 13 101 11 [3,1,10,0,9,5,6,0,8,7,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159288 : Forces 13 101 11 [3,1,0,10,9,5,6,0,8,7,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step159289 : Forces 13 101 11 [3,1,0,0,9,5,6,10,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step159290 : Forces 13 101 11 [3,1,0,0,9,5,6,0,8,7,10,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step94946 : Forces 13 101 10 [3,1,0,0,9,5,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step159286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159287⟩, step159288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159289⟩, True.intro⟩, True.intro⟩, step159290⟩, True.intro⟩
  decide +kernel

theorem step94947 : Forces 13 101 10 [3,1,0,0,0,5,6,9,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step94948 : Forces 13 101 10 [3,1,0,0,0,5,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46281 : Forces 13 101 9 [3,1,0,0,0,5,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step94943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94944⟩, step94945⟩, step94946⟩, True.intro⟩, True.intro⟩, step94947⟩, True.intro⟩, True.intro⟩, step94948⟩, True.intro⟩
  decide +kernel

theorem step94949 : Forces 13 101 10 [3,1,0,0,0,5,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step94950 : Forces 13 101 10 [3,1,9,0,0,5,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step339136 : Forces 13 101 13 [3,1,0,9,0,5,6,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step339137 : Forces 13 101 13 [3,1,12,9,0,5,6,0,0,7,8,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step339138 : Forces 13 101 13 [3,1,0,9,12,5,6,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step398519 : Forces 13 101 14 [3,1,0,9,0,5,6,12,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398520 : Forces 13 101 14 [3,1,13,9,0,5,6,12,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398521 : Forces 13 101 14 [3,1,0,9,13,5,6,12,0,7,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step430069 : Forces 13 101 15 [3,1,0,9,0,5,6,12,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430070 : Forces 13 101 15 [3,1,14,9,0,5,6,12,13,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430071 : Forces 13 101 15 [3,1,0,9,14,5,6,12,13,7,8,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step398522 : Forces 13 101 14 [3,1,0,9,0,5,6,12,13,7,8,2] [] Required := by
  refine splitGap ?_ step430069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430070⟩, True.intro⟩, step430071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339139 : Forces 13 101 13 [3,1,0,9,0,5,6,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step398519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398520⟩, True.intro⟩, step398521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339140 : Forces 13 101 13 [3,1,0,9,0,5,6,0,12,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step243286 : Forces 13 101 12 [3,1,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step339136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339137⟩, True.intro⟩, step339138⟩, True.intro⟩, True.intro⟩, step339139⟩, step339140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159291 : Forces 13 101 11 [3,1,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step243286
  decide +kernel

theorem step94951 : Forces 13 101 10 [3,1,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159291
  decide +kernel

theorem step94952 : Forces 13 101 10 [3,1,0,0,9,5,6,0,0,7,8,2] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step94953 : Forces 13 101 10 [3,1,0,0,0,5,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step94954 : Forces 13 101 10 [3,1,0,0,0,5,6,0,9,7,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46282 : Forces 13 101 9 [3,1,0,0,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step94949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94950⟩, step94951⟩, step94952⟩, True.intro⟩, True.intro⟩, step94953⟩, step94954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20313 : Forces 13 101 8 [3,1,0,0,0,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46277⟩, step46278⟩, step46279⟩, True.intro⟩, True.intro⟩, step46280⟩, step46281⟩, True.intro⟩, step46282⟩, True.intro⟩
  decide +kernel

end Pure13L101
